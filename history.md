# History

For any withdrawn papers, their README files explain the gap and link to the retracted manuscript. For any updated papers, previously published editions remain accessible through the version notes in their README.

## December 25, 2026

**Revision**

*The Erdős–Straus conjecture* ([family 001](CONTENTS.md#family-001)). The second half of the search reduction, the extended dispatch theorem and the no-go theorems for the standard templates, earlier proved on paper only, are now proved in Lean. Citations to Yamamoto, Li Delang and Terzi were checked against the original articles, and the six classes modulo 840 are credited to Yamamoto and Mordell.

*The Erdős–Hajnal threshold* ([family 002](CONTENTS.md#family-002)). H(4), H(5) and H(6) are now proved in Lean, as are the upper bounds H(7) ≤ 4 and H(8) ≤ 4; only the SAT-certified lower bounds H(7) > 3 and H(8) > 3 remain outside Lean. A new lemma proves H(n) ≤ H_EH(n) ≤ H(n) + 1 for the set-mapping convention. The list of n ≤ 20 with H(n) > ⌈log₂ n⌉ no longer includes n = 17.

Both manuscripts were reviewed for mathematics, scope of claims and wording, and now build with Lean and Mathlib 4.37.1. The README shows each Lean proof as a [dependency surface](README.md#two-views-of-the-proofs).

## December 21, 2026

**Initial Release**

*The Erdős–Straus conjecture* ([family 001](CONTENTS.md#family-001), [Erdős problem #242](https://www.erdosproblems.com/242)). Any counterexample must be a prime; the manuscript collects infinite parametric families of solutions with Lean-checked identities, and gives a self-contained proof of a classical obstruction for the standard templates on Mordell's six hard residue classes modulo 840.

*The Erdős–Hajnal threshold* ([family 002](CONTENTS.md#family-002), [Erdős problem #624](https://www.erdosproblems.com/624)). Lean-checked lower bounds for H(n) at and just below powers of two, and exact values of H(n) for n ≤ 8 with SAT certificates. A disproof of the problem, showing H(n) ≤ log₂ n + O(1), was announced by Howe, Huffman, Kohlmeyer and Kruer in November 2026 with Lean proofs; it is not yet refereed, and our lower bounds are consistent with it.

- [Structural reductions and parametric progress on the Erdős–Straus conjecture](preprints/Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026/paper.pdf)
- [The Erdős–Hajnal threshold H(n)](preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/paper.pdf)
