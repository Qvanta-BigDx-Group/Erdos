"""Render one figure per paper using a local Chromium executable.

Usage: python3 visualization/render.py "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
"""
from pathlib import Path
import os, subprocess, sys, tempfile
os.chdir(Path(__file__).resolve().parent)
for i, name in enumerate(['erdos-straus', 'erdos-hajnal']):
    with tempfile.TemporaryDirectory() as profile:
        subprocess.run([sys.argv[1], '--headless', '--no-first-run',
            '--disable-background-networking', '--user-data-dir=' + profile,
            '--window-size=1200,1000', '--force-device-scale-factor=1',
            '--virtual-time-budget=4000',
            '--screenshot=' + str(Path('../figures', name + '.png').resolve()),
            Path('Proof.html').resolve().as_uri() + '#' + str(i)], check=True)
