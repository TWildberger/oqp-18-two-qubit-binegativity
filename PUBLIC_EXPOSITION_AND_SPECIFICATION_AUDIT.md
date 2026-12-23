# Public Exposition & Specification Audit — Open Quantum Problem #18 (`OpenQuantumProblem18`)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 1. Problem Context & Quantum-Information Significance

**Open Quantum Problem 18** (*Qubit bi-negativity*, [oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity](https://oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity)) asks whether the *bi-negativity* operator
$$\lvert \sigma^{T_2} \rvert^{T_2}$$
is positive semidefinite for every two-qubit density matrix $\sigma$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$, where $T_2$ denotes partial transposition on the second qubit and $\lvert X \rvert = \sqrt{X^\dagger X}$ denotes the operator absolute value.

- **Origin (Audenaert, De Moor, Vollbrecht & Werner 2002 [ADVW02]):** Audenaert et al. (*Phys. Rev. A* 66, 032310) showed that whenever $\lvert \sigma^{T_2} \rvert^{T_2} \succeq 0$ holds, one can construct valid PPT operations establishing tight upper bounds on the asymptotic relative entropy of entanglement (matching the Rains bound) and proving that the exact PPT-entanglement cost equals the logarithmic negativity $E_N(\sigma) = \log_2 \|\sigma^{T_2}\|_1$ (whereas bi-negativity positivity can fail in higher dimensions such as $\mathbb{C}^3 \otimes \mathbb{C}^3$).
- **Resolution on $\mathbb{C}^2 \otimes \mathbb{C}^2$ (Ishizaka 2004 [Is04]):** Ishizaka (*Phys. Rev. A* 69, 020301(R), `arXiv:quant-ph/0308056`) proved that $\lvert \sigma^{T_2} \rvert^{T_2} \succeq 0$ holds unconditionally for every two-qubit state $\sigma$.

## 2. Mathematical Proof Architecture (`OQP18Proofs.lean`)

1. **Sanpera–Tarrach–Vidal Single-Negative-Eigenvalue Theorem (`at_most_one_neg_eigenvalue`):** If $X = \sigma^{T_2}$ possessed two orthonormal eigenvectors $u, v$ with negative eigenvalues $\lambda_u, \lambda_v < 0$, solving $\det_{2 \times 2}(z u + v) = 0$ over $\mathbb{C}$ produces a nonzero product vector $w = a \otimes b \in \mathrm{span}\{u, v\}$ satisfying both $\langle w, X w \rangle < 0$ and $\langle w, X w \rangle = \langle a \otimes \bar{b}, \sigma(a \otimes \bar{b})\rangle \ge 0$, a contradiction.
2. **Functional Calculus Rank-1 Splitting (`qubit_binegativity_posSemidef`):** Via `Matrix.IsHermitian.cfc_eq`, `cfc (fun x : ℝ => |x|) X` agrees with spectral diagonalization $U \operatorname{diag}(|\lambda_i|) U^\dagger$. When $X \succeq 0$, $|X|^{T_2} = X^{T_2} = \sigma \succeq 0$. When $X$ has one negative eigenvalue $-\mu < 0$ with normalized eigenvector $\psi$, $P := X + \mu |\psi\rangle\langle\psi|$ satisfies $P \succeq 0$ and $P \psi = 0$, giving $\sigma = P^{T_2} - \mu (|\psi\rangle\langle\psi|)^{T_2} \succeq 0$ and $|X|^{T_2} = P^{T_2} + \mu (|\psi\rangle\langle\psi|)^{T_2}$.
3. **Schmidt Decomposition & Exact `(3+1)` Partial-Bell Determinant Certificate (`sigmaPlus_posSemidef`, algebraic simplification of Ishizaka's two-qubit positivity bound derived by Gemini Carbon under Tyler Wildberger's direction; novelty unknown):**
   - Local unitary $2 \times 2$ SVD (`svd_mat2`) maps $\psi$ to $\psi_0 = c|00\rangle + s|11\rangle$ ($c \ge s \ge 0$, $c^2 + s^2 = 1$). When $s = 0$, $Q_0 = (|\psi_0\rangle\langle\psi_0|)^{T_2} \succeq 0$ and $|X|^{T_2}$ is unitarily congruent to $\sigma_0 + 2\mu Q_0 \succeq 0$.
   - When $0 < s \le c$, projecting $P_0$ onto $\psi_0^\perp = \mathrm{span}\{s|00\rangle - c|11\rangle, |01\rangle, |10\rangle\}$ and applying the invertible diagonal congruence $F = \mu^{-1/2}\operatorname{diag}(s^{-1}, (cs)^{-1/2}, (cs)^{-1/2}, c^{-1})$ maps $\sigma_0$ and $|X|_0^{T_2}$ to $\widehat{\Sigma}_-$ and $\widehat{\Sigma}_+$ over a $3 \times 3$ PSD core $\widetilde{N} = \begin{pmatrix} a & p & q \\ \bar{p} & b_1 & z \\ \bar{q} & \bar{z} & b_2 \end{pmatrix} \succeq 0$ and $r = c^2 / s^2 > 0$.
   - Off-diagonal variable $z$ cancels identically in the exact degree-4 polynomial identity
     $$r \big( \det \widehat{\Sigma}_+ - \det \widehat{\Sigma}_- - 4 \det \widetilde{N} \big) = (r - 1)^2 \Big( 2a(b_1 b_2 - a^2 - 1) - 2b_2 |p|^2 - 2b_1 |q|^2 - 4a \operatorname{Re}(pq) \Big),$$
     and principal minors of $\widehat{\Sigma}_- \succeq 0$ yield $2a(b_1 b_2 - a^2 - 1) - 2b_2 |p|^2 - 2b_1 |q|^2 - 4a \operatorname{Re}(pq) \ge 2(\sqrt{b_1 b_2} - (a - 1))^2 - 4 \ge 4 > 0$, proving $\det \widehat{\Sigma}_+ \ge 0$.
   - Conjugating by the partial-Bell unitary ordering $\{|00\rangle, |11\rangle, |\Psi^+\rangle, |\Psi^-\rangle\}$ makes the top-left $3 \times 3$ submatrix $T_+ = T_- + \operatorname{diag}(2r, 2r^{-1}, 2) \succ 0$ strictly positive definite, and bordered $3 \times 3$ adjugate completion of squares $(\det T_+)^2 (x^\dagger H_+ x) = y^\dagger T_+ y + |x_3|^2 (\det T_+)(\det H_+) \ge 0$ establishes $\widehat{\Sigma}_+ \succeq 0$.

## 3. Specification Audit (`Challenge.lean`, `Solution.lean`, and Upstream Provenance)

1. **Character-for-Character Upstream Alignment (`e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`):** `OpenQuantumProblem18.IsDensityMatrix`, `OpenQuantumProblem18.partialTranspose`, `OpenQuantumProblem18.partialTranspose_partialTranspose`, `OpenQuantumProblem18.IsHermitian.partialTranspose`, and `OpenQuantumProblem18.qubit_binegativity` in `Challenge.lean` and `Solution.lean` match `FormalConjectures/OpenQuantumProblems/18.lean` verbatim (including universe-polymorphic `variable {n m : Type*}`, unbundled `cfc (fun x : ℝ => |x|)`, and `Matrix.PosSemidef`).
2. **Compile-Time & External Kernel Verification (`Audit.lean`, `check_comparator_parity.lean`, `leanchecker`):** `Audit.lean` verifies byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean` and restricts transitive axioms of `OpenQuantumProblem18.qubit_binegativity` strictly to `{propext, Classical.choice, Quot.sound}`.
