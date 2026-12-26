# [Comparator](https://github.com/leanprover/comparator) challenges

Install `comparator`, `landrun`, and `lean4export`, and make them available on `PATH`.
Then, from `lean/`:

```sh
lake update
lake exe cache get
lake env comparator ComparatorChallenges/ErdosStrausPrimeReduction.json
```

The other challenges are checked the same way:

```sh
lake env comparator ComparatorChallenges/ErdosStrausFamilies.json
lake env comparator ComparatorChallenges/ErdosStrausDispatch.json
lake env comparator ComparatorChallenges/ErdosHajnalPowerOfTwo.json
lake env comparator ComparatorChallenges/ErdosHajnalWindow.json
```

Each `.json` file pairs a challenge statement in this folder with the paper's `Main`
module in `Qvanta/`. Comparator checks that the named theorems prove exactly the
challenge statements (including every definition they use), use no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`, and are accepted by the kernel.

## With `lake comparator`

Since Lean v4.35.0, comparator also ships with Lean as `lake comparator`, which needs
no separate installation:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/ErdosStrausPrimeReduction.json
```

Add `--paranoid` to also check with every independent kernel bundled with Lean
(`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`). Its sandbox
needs `bubblewrap`, which exists only on Linux; on macOS, pass
`--inadvisably-no-sandbox`, which is fine for checking this repository's own proofs
but not for judging an untrusted solution.
