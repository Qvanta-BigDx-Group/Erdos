# Mathematics manuscript collection

**2 manuscripts covering 2 result families.**

[**Read the overview PDF**](overview.pdf).

## Manuscript map

Each result description is followed by its constituent manuscripts and their abstracts. Paper titles link directly to PDFs.

<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

<a id="family-001"></a>**001. The Erdős–Straus conjecture ([Erdős problem #242](https://www.erdosproblems.com/242)).** Shows that any counterexample to $`4/n=1/x+1/y+1/z`$ must be a prime, and collects infinite parametric families of solutions, six of them newly formalized, with every identity and the prime and search reductions checked in Lean 4. Gives a short self-contained proof, also checked in Lean, that the standard $`(L,M)`$ templates cannot cover Mordell's six hard residue classes modulo 840, an elementary case of a classical theorem of Schinzel. Partial results toward the classical (not necessarily distinct) form; the problem remains open.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Structural reductions and parametric progress on the Erdős–Straus conjecture](preprints/Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026/paper.pdf)

The Erdős–Straus conjecture asserts that every integer $`n\ge 2`$ admits a representation $`4/n=1/x+1/y+1/z`$; all $`n\le 10^{18}`$ have been verified by computer. We show by elementary means that any counterexample would be a prime, and assemble and extend the classical parametric toolkit: families for even $`n`$, for $`n\equiv 2\pmod 3`$, $`n\equiv 3\pmod 4`$ and $`n\equiv 5\pmod 8`$, Salez–Mordell templates, Chinese-remainder lemmas, and six further families found by targeted search. Bounded searches find no uniform template for $`n\equiv 9\pmod{20}`$ or for Mordell's six classes, and we prove that the standard template shapes cannot cover any of these six classes modulo 840. Every parametric identity, the prime and search reductions, the dispatch theorem and the no-go theorem are machine-checked in Lean 4 with no `sorry`.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a id="family-002"></a>**002. The Erdős–Hajnal threshold H(n) ([Erdős problem #624](https://www.erdosproblems.com/624)).** Lean-checked lower bounds for $`H(n)`$: $`\lceil\log_2 n\rceil\le H(n)\le n`$, $`H(2^k)\ge k+1`$ for $`k\ge 4`$ (the cases $`k=2,3`$ follow from the SAT values below), and an extension of the $`+1`$ to a window just below each power of two, which we have not found in the literature. Exact values of $`H(n)`$ for $`n\le 8`$ by SAT with DRAT certificates, confirming earlier computations; the values for $`n\le 6`$ and the upper bounds for $`n=7,8`$ are also proved in Lean. A written disproof of the conjecture, $`H(n)\le\log_2 n+O(1)`$, by Howe, Huffman, Kohlmeyer and Kruer (2026, not yet refereed) has Lean formalizations; the bounds here are consistent with it.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[The Erdős–Hajnal threshold H(n)](preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/paper.pdf)

Erdős and Hajnal proved $`\log_2 n\le H(n)<\log_2 n+O(\log_2\log_2 n)`$ and conjectured $`H(n)-\log_2 n\to\infty`$. A written disproof, $`H(n)\le\log_2 n+O(1)`$, with Lean formalizations, was made public in 2026 by Howe, Huffman, Kohlmeyer and Kruer; it is not refereed and we have not checked its proof. We fix notation, record equivalent reformulations, and give bounds that hold either way: $`\lceil\log_2 n\rceil\le H(n)\le n`$ and $`H(2^k)\ge k+1`$ for $`k\ge 2`$ (known; we give a complete version of Alon's argument as an alternative proof). Alon's argument extends the $`+1`$ to $`2^k-\lfloor k/2\rfloor+2\le n\le 2^k`$ for $`k\ge 4`$, which we have not found in the literature. We analyse the limits of the method with a sharp example and give an independent SAT computation of $`H(n)`$ for $`n\le 8`$ with DRAT-checked lower bounds; the values for $`n\le 6`$ and the upper bounds for $`n=7,8`$ are also proved in Lean.

</td>
</tr></tbody>
</table>
