"""Build visualization/Proof.html from the compiled Lean proofs.

Run from the repository root after `lake build` in lean/:
    python3 visualization/map.py            # extract, then build the page
    SKIP_EXTRACT=1 python3 visualization/map.py
    PROFILE=1 python3 visualization/map.py  # also re-measure file times
"""

import glob, html, json, os, re, subprocess

def load_json(path):
    with open(path) as fh:
        return json.load(fh)

def write_text(path, text):
    with open(path, 'w') as fh:
        fh.write(text)

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', 'lean')
PAPERS = [('ES', 'Erdős–Straus', 'Qvanta/NumberTheory/ErdosStraus'),
          ('EH', 'Erdős–Hajnal threshold', 'Qvanta/Combinatorics/ErdosHajnalThreshold')]
# label, paper, declaration, thesis
THEOREMS = [
    ('Prime reduction', 0, 'ErdosStraus.disproof_requires_prime_counterexample',
     'A counterexample to the Erdős–Straus conjecture would have to include a prime.'),
    ('Six parametric families', 0, 'ErdosStraus.erdosStraus_72t17',
     'Six new families, among them n = 72t + 17, each with an explicit solution of 4/n = 1/x + 1/y + 1/z.'),
    ('Search reduction', 0, 'ErdosStraus.of_primes_le',
     'If every prime p ≤ B has a solution, so does every n with 2 ≤ n ≤ B.'),
    ('Extended dispatch', 0, 'ErdosStraus.crt_ext',
     'Every n ≥ 2 with n ≡ 2 (mod 5), or n ≡ 3, 5 or 6 (mod 7), has a solution.'),
    ('No-go theorem', 0, 'ErdosStraus.LM_nogo_A',
     'No family of the paper’s linear form covers a Mordell residue class modulo 840.'),
    ('H(2^k) ≥ k + 1', 1, 'not_achievable_pow2_k',
     'For k ≥ 4, no map on 2^k points works at threshold k, so H(2^k) ≥ k + 1.'),
    ('Window bound', 1, 'window_lower_not_achievable',
     'For k ≥ 4 and 2^k − ⌊k/2⌋ + 2 ≤ n ≤ 2^k, H(n) ≥ k + 1.'),
    ('Small values', 1, 'H6', 'H(4) = H(5) = H(6) = 3, proved in Lean.'),
    ('H(7) and H(8)', 1, 'H8',
     'H(7) = H(8) = 4: the upper bounds are proved in Lean, the lower bounds are SAT-certified outside Lean.'),
]

def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, check=True, capture_output=True, text=True).stdout

def profile():
    times = {}
    for _, _, d in PAPERS:
        for f in sorted(glob.glob(os.path.join(LEAN, d, '*.lean'))):
            rel = os.path.relpath(f, LEAN)
            out = subprocess.run(['lake', 'env', 'lean', '--profile', rel], cwd=LEAN,
                                 capture_output=True, text=True).stdout
            block = out[out.rfind('cumulative profiling times:'):]
            total = sum(float(v) * (1e-3 if u == 'ms' else 1)
                        for k, v, u in re.findall(r'\n\t(.+?) ([\d.]+)(ms|s)\b', block) if k != 'import')
            times[rel[:-5].replace('/', '.')] = round(total, 1)
    with open(os.path.join(HERE, 'times.json'), 'w') as fh:
        json.dump(times, fh, indent=1, sort_keys=True)

if os.environ.get('PROFILE'):
    profile()
if not os.environ.get('SKIP_EXTRACT'):
    run(['lake', 'env', 'lean', '../visualization/Extract.lean'], LEAN)

decls = load_json(os.path.join(HERE, 'decls.json'))
times = load_json(os.path.join(HERE, 'times.json'))
rev = run(['git', 'rev-parse', 'HEAD'], HERE).strip()
mrev = next(p['rev'] for p in load_json(os.path.join(LEAN, 'lake-manifest.json'))['packages']
            if p['name'] == 'mathlib')
REPO = f'https://github.com/Qvanta-BigDx-Group/Erdos/blob/{rev}/lean/'
MATH = f'https://github.com/leanprover-community/mathlib4/blob/{mrev}/'
comparator = {}
for f in sorted(glob.glob(os.path.join(LEAN, 'ComparatorChallenges', '*.json'))):
    for t in load_json(f)['theorem_names']:
        comparator[t] = os.path.basename(f)[:-5]

def url(base, x):
    return base + x['module'].replace('.', '/') + '.lean' + (f"#L{x['start']}-L{x['end']}" if x['start'] else '')

def graph(tag, title, roots):
    ds = sorted(decls[tag]['decls'], key=lambda x: (x['module'], x['start']))
    rs = sorted(decls[tag]['roots'], key=lambda x: x['name']) if roots else []
    short = {x['name']: x['module'].split('.')[-1] + '.' + x['name'] for x in ds}
    names = ['Main'] + [short[x['name']] for x in ds] + [x['name'] for x in rs]
    ix = {n: i for i, n in enumerate(names)}
    rix = {x['name']: ix[x['name']] for x in rs}
    used = {d for x in ds for d in x['deps']}
    edges = [[ix[short[x['name']]] for x in ds if x['name'] not in used]]
    lines, meta = [0], [['', 'root', 0, 0, [], '', 0, 0]]
    for x in ds:
        edges.append(sorted({ix[short[d]] for d in x['deps']} | ({rix[m] for m in x['mathlib']} if roots else set())))
        lines.append(x['end'] - x['start'] + 1 if x['start'] else 0)
        meta.append([x['module'], x['kind'], x['start'], x['end'], sorted(x['axioms']), url(REPO, x), len(x['mathlib']), 0])
    for x in rs:
        edges.append([])
        lines.append(x['end'] - x['start'] + 1 if x['start'] else 0)
        meta.append([x['module'], x['kind'], x['start'], x['end'], [], url(MATH, x), 0, 1])
    return [title, names, edges, lines, meta], short

data, shorts = [], {}
for roots in (False, True):
    for tag, title, _ in PAPERS:
        g, shorts[tag] = graph(tag, title, roots)
        data.append(g)
for k, (title, names, edges, *_) in enumerate(data[:2]):
    depth, q = {0: 0}, [0]
    for i in q:
        for j in edges[i]:
            if j not in depth:
                depth[j] = depth[i] + 1; q.append(j)
    print(f'{title}: {len(names) - 1} declarations, {sum(map(len, edges[1:]))} dependencies, '
          f'{len(edges[0])} top results, depth {max(depth.values())}, {len(data[k + 2][1]) - len(names)} Mathlib roots')

theorems = []
for label, paper, name, thesis in THEOREMS:
    theorems.append([label, paper, shorts[PAPERS[paper][0]][name], thesis])
info = {'theorems': theorems, 'times': times,
        'comparator': {shorts[t][n]: c for t, _, _ in PAPERS for n, c in comparator.items() if n in shorts[t]}}
options = ''.join(f'<option>{k + 1}　{html.escape(t[0])}</option>' for k, t in enumerate(THEOREMS))
with open(os.path.join(HERE, 'template.html')) as fh:
    page = fh.read()
page = page.replace('THEOREM_OPTIONS', options).replace('INFO_DATA', json.dumps(info, ensure_ascii=False)) \
           .replace('GRAPH_DATA', json.dumps(data, ensure_ascii=False, separators=(',', ':')))
write_text(os.path.join(HERE, 'Proof.html'), page)
print('wrote Proof.html,', len(page.encode()), 'bytes')
