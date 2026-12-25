# Comparator challenges

Each `.json` file pairs a challenge statement in this folder with the theorem
that proves it in `Qvanta/`. Comparator checks that the solution proves exactly
the challenge statement (including every definition it uses), uses no axioms
beyond `propext`, `Quot.sound` and `Classical.choice`, and is accepted by the
kernel.

Comparator ships with Lean as `lake comparator` (Lean v4.35.0 and later), so
nothing else needs installing. From `lean/`:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/ErdosStrausPrimeReduction.json
lake comparator --config ComparatorChallenges/ErdosStrausFamilies.json
lake comparator --config ComparatorChallenges/ErdosStrausDispatch.json
lake comparator --config ComparatorChallenges/ErdosHajnalPowerOfTwo.json
lake comparator --config ComparatorChallenges/ErdosHajnalWindow.json
```

Each run exits with status 0 when the solution is accepted. Add `--paranoid` to
also check with every independent kernel bundled with Lean (`leanchecker-paranoid`,
`lean4lean`, `nanoda`, `con-leche`, `con-ron`).

The sandbox comparator uses for building the solution needs `bubblewrap`,
which exists only on Linux. On macOS, pass `--inadvisably-no-sandbox`. That is
fine for checking this repository's own proofs, but not for judging an
untrusted solution.

All five challenges were accepted on December 25, 2026 by Lean v4.37.1 with
`--paranoid` (all six kernels; run on macOS without the sandbox).
