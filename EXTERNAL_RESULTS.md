# External results used in the formalization

The formal statements are in [CompactnessLikeResolvability.lean](LeanProofs/Problems/CompactnessLikeResolvability.lean). Search for the names below or run `lake env lean Audit.lean`. The seven propositions occur as theorem parameters. The project does not supply proofs of these propositions. Matching the formal encodings with the cited literature is a mathematical reading of the definitions.

## Theorem 1.1 and its consequences

The parameters are in the namespace `LeanProofs.CompactnessLikeResolvability.ClassicalInputs`. A tree's size is the size of the disjoint union of its levels. A branch selects compatible nodes through all the levels.

### SH-01 · ClassicalShelahRegular

For an uncountable regular first exponent $d$ with $2^{<d}<2^d$, either every regular $v\le 2^d$ admits a tree of size at most $d$ with at least $v$ branches of height $d$, or there is a cardinal $d<\mu\le 2^{<d}$ of cofinality $d$ with all three properties below.

* For $d<s<\mu$ and $\mathrm{cf}(s)\le d$, all values represented in $\mathrm{pp}_d(s)$ have a common upper bound below $\mu$.
* For every infinite $a$ with $a^+\le 2^d$ there is a tree of height $d$ with levels of size less than $\mu$ and at least $a^+$ branches.
* For $d<v<\mu$ there is a tree of size $d$ with at least $v$ branches of a common height.

This uses the second case of the proof of Lemma 3.3, pp. 76–78, with both parameters equal to $d$, in S. Shelah, [Further cardinal arithmetic](https://shelah.logic.at/papers/430/), Israel J. Math. 95 (1996), 61–114. Lean proves the gap needed in this application in `first_exponent_gap`.

### SH-02 · ClassicalShelahSingular

For singular $d$ with $d<2^{<d}<2^d$, every regular $d<v<2^{<d}$ admits a tree of size less than $d$ with at least $v$ branches of a common height. There is also a regular $h>d$ such that every regular $v\le 2^d$ admits a tree of size at most $d^{\mathrm{cf}(d)}$ with at least $v$ branches of height $h$. This uses Claim 3.4(3) of Shelah, p. 78.

### SH-03 · ClassicalShelahJumps

Start with infinite $d_0$ and take $d_{n+1}$ least with $2^{d_{n+1}}>2^{d_n}$. If $\sum_{n<\omega}d_n<2^{d_0}$, then for infinitely many $n$ there is a single $d_n\le\mu_n<d_{n+1}$ such that for every regular $v\le 2^{d_n}$ a tree of size $\mu_n$ has at least $v$ branches of height $d_n$. This uses Claim 3.4(1) of Shelah, p. 78.

### PCF-01 · ClassicalCovVsPp

Suppose $\omega_1\le\mathrm{cf}(s)\le d$, $d^+<s$, and $b$ bounds the true cofinalities represented for $\Gamma(d^+,\omega_1)$ at $s$. On any set of size $s$ there is a family of at most $b$ subsets of size less than $s$ such that each subset of size at most $d$ is covered by countably many members. This is the upper bound for the covering number in T. Eisworth, [The pseudopower dichotomy](https://arxiv.org/abs/2101.12687), Theorem 1.5.1, equation (1.5.2). See Definitions 1.4.1–1.4.2 for the representation convention. Lean encodes the ideal via its dual filter.

## Theorem 1.2 and the corollary at the end of Section 6

Each input in `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula` has the form `TableauProves zfcTheory sentence`. The project checks closedness, interprets each sentence in arbitrary models using soundness, and proves the consistency transfer. The three ZFC derivations themselves are assumptions. The source theory includes the existence of an ω₁-strongly compact cardinal. The target theory includes CH and one assertion covering all regular cardinals above the continuum.

### BM-01 · ClassicalBagariaMagidorProof

`schAboveSentence` asserts the following consequence of SCH. If $\zeta$ is ω₁-strongly compact, $t>\zeta$ is singular, $\nu=\mathrm{cf}(t)$ and $2^\nu<t$, then $t^\nu\le t^+$. The compactness condition means that every $\zeta$-complete filter extends to a countably complete ultrafilter. See J. Bagaria and M. Magidor, [On ω₁-strongly compact cardinals](https://doi.org/10.1017/jsl.2013.12), J. Symbolic Logic 79 (2014), 266–278. The formal interpretation is `schAboveSentence_iff`.

### RE-01 · ClassicalRealFieldProof

`realFieldSentence` asserts the existence of a Dedekind complete ordered field. See K. Hrbacek and T. Jech, *Introduction to Set Theory*, 3rd ed. (1999), Chapter 10, §2, Theorem 2.8, p. 178. The formal interpretation is `realFieldSentence_iff`. The assumption supplies the ordered field, without the later topological conclusions about its interval.

### LP-01 · ClassicalLipinProof

`lipinSentence` concerns an uncountable cardinal $\tau$ and a $T_1$ space $L$ with at least two points and density at most $\tau$. The power $L^{2^\tau}$ has a submaximal subspace of cardinality $\tau$ meeting every nonempty open set of the power in $\tau$ points. See A. E. Lipin, [On resolvability, connectedness and pseudocompactness](https://arxiv.org/abs/2308.01259v2), Theorem 3.3. The formal interpretation is `lipinSentence_iff`.

## Theorems 1.3 and 1.4

Neither theorem depends on the seven parameters above. In Theorem 1.4, `hGCH` states that $2^b=b^+$ for every infinite cardinal $b$ in the relevant universe.
