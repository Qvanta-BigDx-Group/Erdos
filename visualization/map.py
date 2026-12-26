"""Build Proof.html: the declaration dependency graph of each paper's Lean proof.

Run from the repository root after `lake build` in lean/:  python3 visualization/map.py
Extract.lean asks Lean for the constants each declaration's type and proof use;
only declarations of the paper's own modules are kept (Mathlib and Lean core are excluded).
"""
from pathlib import Path
import collections, json, os, subprocess
here = Path(__file__).resolve().parent
lean = here.parent / 'lean'
if not os.environ.get('SKIP_EXTRACT'):
    subprocess.run(['lake', 'env', 'lean', str(here / 'Extract.lean')], cwd=lean, check=True)
decls = json.loads((here / 'decls.json').read_text())
repo = 'https://github.com/Qvanta-BigDx-Group/Erdos/blob/main/lean/'
data = []
for tag, title in [('ES', 'Erdős–Straus'), ('EH', 'Erdős–Hajnal threshold')]:
    rows = sorted(decls[tag], key=lambda d: (d['module'], d['start'], d['name']))
    label = lambda d: d['module'].split('.')[-1] + '.' + d['name']
    names = [label(d) for d in rows]
    ids = {d['name']: i for i, d in enumerate(rows)}
    edges = [[ids[n] for n in d['deps'] if n in ids and ids[n] != i] for i, d in enumerate(rows)]
    used = {j for e in edges for j in e}
    tops = [i for i in range(len(rows)) if i not in used]
    lines = [max(1, d['end'] - d['start'] + 1) for d in rows]
    urls = [repo + d['module'].replace('.', '/') + '.lean#L%d-L%d' % (d['start'], d['end']) for d in rows]
    names.append('Main'); edges.append(tops); lines.append(0)
    urls.append(repo + rows[0]['module'].rsplit('.', 1)[0].replace('.', '/') + '/Main.lean')
    q = collections.deque([len(names) - 1]); depth = {q[0]: 0}
    while q:
        i = q.popleft()
        for j in edges[i]:
            if j not in depth:
                depth[j] = depth[i] + 1; q.append(j)
    print(title, len(rows), 'declarations', sum(map(len, edges[:-1])), 'dependencies',
          len(tops), 'top results', 'depth', max(depth.values()), flush=True)
    data.append([title, names, edges, lines, urls])
(here / 'graph.json').write_text(json.dumps(data, separators=(',', ':'), ensure_ascii=False))
(here / 'Proof.html').write_text((here / 'template.html').read_text()
    .replace('BODY_CODE', (here / 'body.js').read_text())
    .replace('GRAPH_DATA', (here / 'graph.json').read_text()))
