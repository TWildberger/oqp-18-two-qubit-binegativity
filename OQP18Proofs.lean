/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proof Module for Open Quantum Problem 18: Qubit Bi-Negativity (`OQP18Proofs.lean`)

Establishes unconditionally over stock Mathlib `v4.36.0` (`0 sorry`, `0 admit`, `0 native_decide`)
Ishizaka's theorem ([Is04], *Phys. Rev. A* 69, 020301(R)): for every positive semidefinite
two-qubit operator $\sigma$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$, the bi-negativity
$\lvert \sigma^{T_2} \rvert^{T_2}$ is positive semidefinite.

## Proof Architecture
1. **Sanpera–Tarrach–Vidal Partial-Transpose Spectrum Bound (`at_most_one_neg_eigenvalue`):**
   Every two-dimensional subspace of $\mathbb{C}^2 \otimes \mathbb{C}^2$ contains a nonzero product
   vector $a \otimes b$ (obtained via quadratic root solving over $\mathbb{C}$ on the $2 \times 2$
   matrix determinant), on which $\langle a \otimes b, \sigma^{T_2}(a \otimes b) \rangle =
   \langle a \otimes \bar{b}, \sigma(a \otimes \bar{b}) \rangle \ge 0$. Hence $X = \sigma^{T_2}$
   has at most one negative eigenvalue.
2. **Continuous Functional Calculus Rank-1 Decomposition:**
   When all eigenvalues of $X$ are nonnegative, `cfc (fun x : ℝ => |x|) X = X` and
   $(|X|)^{T_2} = X^{T_2} = \sigma \succeq 0$. When $X$ has a single negative eigenvalue $-\mu < 0$
   with normalized eigenvector $\psi$, $P := X + \mu |\psi\rangle\langle\psi|$ satisfies
   $P \succeq 0$ and $P \psi = 0$, while $\sigma = P^{T_2} - \mu (|\psi\rangle\langle\psi|)^{T_2}$
   and $|X|^{T_2} = P^{T_2} + \mu (|\psi\rangle\langle\psi|)^{T_2}$.
3. **Schmidt Decomposition & Exact $(3+1)$ Bell-Schur Determinant Identity
   (`sigmaPlus_posSemidef`):**
   Local unitary Schmidt factorization reduces $\psi$ to $c |00\rangle + s |11\rangle$
   ($c \ge s \ge 0$, $c^2 + s^2 = 1$). For $s = 0$, $(|\psi\rangle\langle\psi|)^{T_2} \succeq 0$
   immediately. For $0 < s \le c$, simultaneous local diagonal rescaling transforms $\sigma$ and
   $|X|^{T_2}$ to normalized $4 \times 4$ matrices $\widehat{\Sigma}_-$ and $\widehat{\Sigma}_+$
   governed by a $3 \times 3$ PSD core $\widetilde{N} \succeq 0$ and $r = c^2 / s^2 > 0$, satisfying
   the exact polynomial determinant identity
   $$r \big( \det \widehat{\Sigma}_+ - \det \widehat{\Sigma}_- - 4 \det \widetilde{N} \big)
     = (r - 1)^2 \big( 2a(b_1 b_2 - a^2 - 1) - 2b_2 |p|^2 - 2b_1 |q|^2 - 4a \operatorname{Re}(pq) \big),$$
   whose right-hand bracket is $\ge 4(r - 1)^2 \ge 0$, while in the partial-Bell basis
   $\{|00\rangle, |11\rangle, |\Psi^+\rangle, |\Psi^-\rangle\}$ the top-left $3 \times 3$ block of
   $\widehat{\Sigma}_+$ strictly dominates $\widehat{\Sigma}_-\big|_{3 \times 3} +
   \operatorname{diag}(2r, 2r^{-1}, 2) \succ 0$. Bordered $3 \times 3$ adjugate completion of
   squares yields $\widehat{\Sigma}_+ \succeq 0$ and hence $|X|^{T_2} \succeq 0$.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OQP18Proofs

noncomputable section

abbrev Idx4 := Fin 2 × Fin 2
abbrev Vec2 := Fin 2 → ℂ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev Op4 := Matrix Idx4 Idx4 ℂ

/-- Partial transpose on the second tensor factor, definitionally equal (`rfl`) to
`OpenQuantumProblem18.partialTranspose`. -/
def partialTranspose18 {n m : Type*} (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

private lemma partialTranspose18_involutive (X : Op4) :
    partialTranspose18 (partialTranspose18 X) = X :=
  rfl

private lemma partialTranspose18_add (X Y : Op4) :
    partialTranspose18 (X + Y) = partialTranspose18 X + partialTranspose18 Y :=
  rfl

private lemma partialTranspose18_sub (X Y : Op4) :
    partialTranspose18 (X - Y) = partialTranspose18 X - partialTranspose18 Y :=
  rfl

private lemma partialTranspose18_smul (c : ℂ) (X : Op4) :
    partialTranspose18 (c • X) = c • partialTranspose18 X :=
  rfl

private lemma partialTranspose18_isHermitian {X : Op4} (hX : X.IsHermitian) :
    (partialTranspose18 X).IsHermitian := by
  ext i j
  have := congrFun (congrFun hX (i.1, j.2)) (j.1, i.2)
  simpa [partialTranspose18, Matrix.conjTranspose_apply] using this

private lemma conj_mul_eq_normSq (z : ℂ) : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma star_mul_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, conj_mul_eq_normSq]

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma unitary_star_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    star U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa using Matrix.mem_unitaryGroup_iff'.mp hU

/-! ## Section 1: Quadratic Roots in `ℂ`, Rank-1 Factorization, and Sanpera–Tarrach–Vidal Bound -/

private lemma complex_exists_sq_eq (w : ℂ) : ∃ d : ℂ, d * d = w := by
  let x : ℝ := w.re
  let y : ℝ := w.im
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hx_le_r : |x| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hrx_pos : 0 ≤ (r + x) / 2 := by linarith [(abs_le.mp hx_le_r).1]
  have hrmx_pos : 0 ≤ (r - x) / 2 := by linarith [(abs_le.mp hx_le_r).2]
  let u : ℝ := Real.sqrt ((r + x) / 2)
  let v₀ : ℝ := Real.sqrt ((r - x) / 2)
  let v : ℝ := if 0 ≤ y then v₀ else -v₀
  have hu_sq : u ^ 2 = (r + x) / 2 := Real.sq_sqrt hrx_pos
  have hv₀_sq : v₀ ^ 2 = (r - x) / 2 := Real.sq_sqrt hrmx_pos
  have hv_sq : v ^ 2 = (r - x) / 2 := by
    by_cases hy : 0 ≤ y <;> simp [v, hy, hv₀_sq]
  have huv : 2 * (u * v) = y := by
    have huv₀ : u * v₀ = |y| / 2 := by
      have hmul : u * v₀ = Real.sqrt (((r + x) / 2) * ((r - x) / 2)) :=
        (Real.sqrt_mul hrx_pos _).symm
      have hprod : ((r + x) / 2) * ((r - x) / 2) = (y / 2) ^ 2 := by
        nlinarith [hr_sq]
      rw [hmul, hprod, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_cases hy : 0 ≤ y
    · simp only [v, hy, ↓reduceIte]
      rw [huv₀, abs_of_nonneg hy]
      ring
    · simp only [v, hy, ↓reduceIte]
      push Not at hy
      rw [mul_neg, huv₀, abs_of_neg hy]
      ring
  refine ⟨⟨u, v⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    nlinarith [hu_sq, hv_sq]
  · simp only [Complex.mul_im]
    linarith [huv]

private lemma complex_exists_quad_root {a b c : ℂ} (ha : a ≠ 0) :
    ∃ z : ℂ, a * (z * z) + b * z + c = 0 := by
  obtain ⟨d, hd⟩ := complex_exists_sq_eq (b * b - 4 * a * c)
  refine ⟨(-b + d) / (2 * a), ?_⟩
  have h2a : (2 : ℂ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  field_simp [ha, h2a]
  have hkey : (-b + d) * (-b + d + b * 2) + a * 2 ^ 2 * c = d * d - (b * b - 4 * a * c) := by
    ring
  rw [hkey, hd, sub_self]
  ring

private lemma factor_rank_one_2x2 {W : Mat2} (_hW : W ≠ 0)
    (hdet : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 0) :
    ∃ x y : Vec2, ∀ i j, W i j = x i * y j := by
  by_cases h00 : W 0 0 ≠ 0
  · refine ⟨![W 0 0, W 1 0], ![(1 : ℂ), W 0 1 / W 0 0], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    · exact (mul_div_cancel₀ _ h00).symm
    · field_simp [h00]
      linear_combination hdet
  · push Not at h00
    by_cases h10 : W 1 0 ≠ 0
    · have h01 : W 0 1 = 0 := by
        have : W 0 1 * W 1 0 = 0 := by linear_combination -hdet + W 1 1 * h00
        exact (mul_eq_zero.mp this).resolve_right h10
      refine ⟨![(0 : ℂ), W 1 0], ![(1 : ℂ), W 1 1 / W 1 0], ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01]
      exact (mul_div_cancel₀ _ h10).symm
    · push Not at h10
      refine ⟨![W 0 1, W 1 1], ![(0 : ℂ), 1], ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h00, h10]

private lemma pt_prodVec_rayleigh_nonneg {σ : Op4} (hσ : σ.PosSemidef)
    {w : Idx4 → ℂ} (hw_ne : w ≠ 0)
    (hdet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0) :
    0 ≤ (star w ⬝ᵥ (partialTranspose18 σ *ᵥ w)).re := by
  let W : Mat2 := fun i j => w (i, j)
  have hW_ne : W ≠ 0 := by
    intro h0
    apply hw_ne
    ext ⟨i, j⟩
    exact congrFun (congrFun h0 i) j
  obtain ⟨a, b, hab⟩ := factor_rank_one_2x2 hW_ne hdet
  let w' : Idx4 → ℂ := fun p => a p.1 * star (b p.2)
  have hw_eq : ∀ p : Idx4, w p = a p.1 * b p.2 := fun p => hab p.1 p.2
  have hray : star w ⬝ᵥ (partialTranspose18 σ *ᵥ w) = star w' ⬝ᵥ (σ *ᵥ w') := by
    simp only [dotProduct, mulVec, partialTranspose18, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, hw_eq, w', star_mul', star_star]
    ring
  rw [hray]
  exact (Complex.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg w')).1

private lemma unitary_col_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    star (fun p => U p i) ⬝ᵥ (fun p => U p j) = if i = j then 1 else 0 := by
  have hcol : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hij := congrFun (congrFun hcol i) j
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, dotProduct, Matrix.one_apply] using hij

private lemma unitary_diag_mulVec_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) (i : ι) :
    (U * Matrix.diagonal d * star U) *ᵥ (fun p => U p i) = d i • (fun p => U p i) := by
  have hcol : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h1 : star U *ᵥ (fun p => U p i) = Pi.single i 1 := by
    ext k
    have hk := congrFun (congrFun hcol k) i
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hk
  have h2 : Matrix.diagonal d *ᵥ (Pi.single i (1 : ℂ)) = d i • Pi.single i 1 := by
    ext k
    by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
  have h3 : U *ᵥ (Pi.single i (1 : ℂ)) = fun p => U p i := by
    ext p
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2,
    Matrix.mulVec_smul, h3]

/-- **Sanpera–Tarrach–Vidal (1998):** The partial transpose $X = \sigma^{T_2}$ of any positive
semidefinite two-qubit operator $\sigma \succeq 0$ has at most one negative eigenvalue. -/
theorem at_most_one_neg_eigenvalue {σ : Op4} (hσ : σ.PosSemidef)
    (hX : (partialTranspose18 σ).IsHermitian) {i j : Idx4}
    (hi : hX.eigenvalues i < 0) (hj : hX.eigenvalues j < 0) : i = j := by
  by_contra hij
  let X : Op4 := partialTranspose18 σ
  let U : Op4 := (hX.eigenvectorUnitary : Op4)
  have hU : U ∈ Matrix.unitaryGroup Idx4 ℂ := hX.eigenvectorUnitary.property
  let ev : Idx4 → ℝ := hX.eigenvalues
  have hspec : X = U * Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) * star U := by
    simpa [X, U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.spectral_theorem
  let u : Idx4 → ℂ := fun p => U p i
  let v : Idx4 → ℂ := fun p => U p j
  have huu : star u ⬝ᵥ u = 1 := by simpa using unitary_col_dot hU i i
  have hvv : star v ⬝ᵥ v = 1 := by simpa using unitary_col_dot hU j j
  have huv : star u ⬝ᵥ v = 0 := by simpa [hij] using unitary_col_dot hU i j
  have hvu : star v ⬝ᵥ u = 0 := by simpa [Ne.symm hij] using unitary_col_dot hU j i
  have hXu : X *ᵥ u = ((ev i : ℝ) : ℂ) • u := by
    rw [hspec]; exact unitary_diag_mulVec_col hU (fun k => ((ev k : ℝ) : ℂ)) i
  have hXv : X *ᵥ v = ((ev j : ℝ) : ℂ) • v := by
    rw [hspec]; exact unitary_diag_mulVec_col hU (fun k => ((ev k : ℝ) : ℂ)) j
  by_cases hdet_u : u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0) = 0
  · have hu_ne : u ≠ 0 := by
      intro h0; simp [h0] at huu
    have hnn := pt_prodVec_rayleigh_nonneg hσ hu_ne hdet_u
    have hneg : (star u ⬝ᵥ (X *ᵥ u)).re = ev i := by
      rw [hXu, dotProduct_smul, huu, smul_eq_mul, mul_one, Complex.ofReal_re]
    linarith
  · let a_q : ℂ := u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0)
    let b_q : ℂ := u (0, 0) * v (1, 1) + v (0, 0) * u (1, 1) - u (0, 1) * v (1, 0) - v (0, 1) * u (1, 0)
    let c_q : ℂ := v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)
    obtain ⟨z, hz⟩ := complex_exists_quad_root (a := a_q) (b := b_q) (c := c_q) hdet_u
    let w : Idx4 → ℂ := z • u + v
    have hw_ne : w ≠ 0 := by
      intro h0
      have hvw : star v ⬝ᵥ w = 0 := by simp [h0]
      have hvw1 : star v ⬝ᵥ w = 1 := by
        simp [w, dotProduct_add, dotProduct_smul, hvu, hvv]
      exact one_ne_zero (hvw1.symm.trans hvw)
    have hdet_w : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0 := by
      have hid : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = a_q * (z * z) + b_q * z + c_q := by
        simp only [w, a_q, b_q, c_q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hid, hz]
    have hnn := pt_prodVec_rayleigh_nonneg hσ hw_ne hdet_w
    have hXw : star w ⬝ᵥ (X *ᵥ w) =
        ((Complex.normSq z * ev i + ev j : ℝ) : ℂ) := by
      have h1 : X *ᵥ w = (z * (ev i : ℂ)) • u + (ev j : ℂ) • v := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, hXu, hXv, smul_smul]
      rw [h1]
      simp only [w, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, huu, hvv, huv, hvu, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      calc z * (ev i : ℂ) * star z + (ev j : ℂ)
          = (star z * z) * (ev i : ℂ) + (ev j : ℂ) := by ring
        _ = ((Complex.normSq z * ev i + ev j : ℝ) : ℂ) := by
            rw [star_mul_eq_normSq]; push_cast; ring
    have hre : (star w ⬝ᵥ (X *ᵥ w)).re = Complex.normSq z * ev i + ev j := by
      rw [hXw, Complex.ofReal_re]
    have hle : Complex.normSq z * ev i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg z) hi.le
    linarith

/-! ## Section 2: `2 × 2` SVD / Two-Qubit Schmidt Factorization -/

private def swapMat2 : Mat2 := !![0, 1; 1, 0]

private lemma swapMat2_mem_unitary : swapMat2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

private lemma svd_mat2 (M : Mat2) :
    ∃ (U_L U_R : Mat2) (s₁ s₂ : ℝ),
      U_L ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      U_R ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      0 ≤ s₂ ∧ s₂ ≤ s₁ ∧
      M = U_L * Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] * star U_R := by
  let H : Mat2 := Mᴴ * M
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : H.IsHermitian := hH_psd.isHermitian
  let U0 : Mat2 := (hH.eigenvectorUnitary : Mat2)
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := hH.eigenvectorUnitary.property
  let ev : Fin 2 → ℝ := hH.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hH_psd.eigenvalues_nonneg
  have hspec0 : H = U0 * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * star U0 := by
    have hraw : H = U0 * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U0 := by
      simpa [U0, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hdiag_ev : Matrix.diagonal (RCLike.ofReal ∘ ev) =
        Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] := by
      refine congrArg Matrix.diagonal ?_
      ext i
      fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one]
    rw [hraw, hdiag_ev]
  have hordered : ∃ (U_R : Mat2) (σ₀ σ₁ : ℝ),
      U_R ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ 0 ≤ σ₁ ∧ σ₁ ≤ σ₀ ∧
      H = U_R * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] * star U_R := by
    by_cases hle : ev 1 ≤ ev 0
    · exact ⟨U0, ev 0, ev 1, hU0, hev_nn 1, hle, hspec0⟩
    · push Not at hle
      refine ⟨U0 * swapMat2, ev 1, ev 0, Submonoid.mul_mem _ hU0 swapMat2_mem_unitary,
        hev_nn 0, le_of_lt hle, ?_⟩
      have hswap_diag : swapMat2 * Matrix.diagonal ![(ev 1 : ℂ), (ev 0 : ℂ)] * star swapMat2 =
          Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [swapMat2, Fin.zero_eta, Fin.mk_one]
      rw [star_mul, hspec0, ← hswap_diag]
      simp only [Matrix.mul_assoc]
  obtain ⟨U_R, σ₀, σ₁, hU_R, hσ₁, hσ₁₀, hH_eq⟩ := hordered
  let s₁ : ℝ := Real.sqrt σ₀
  let s₂ : ℝ := Real.sqrt σ₁
  have hs₂_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₂₁ : s₂ ≤ s₁ := Real.sqrt_le_sqrt hσ₁₀
  have hσ₀_nn : 0 ≤ σ₀ := le_trans hσ₁ hσ₁₀
  have hs₁_sq : s₁ * s₁ = σ₀ := Real.mul_self_sqrt hσ₀_nn
  have hs₂_sq : s₂ * s₂ = σ₁ := Real.mul_self_sqrt hσ₁
  let N : Mat2 := M * U_R
  have hU_R_star_mul : star U_R * U_R = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_R
  have hU_R_mul_star : U_R * star U_R = 1 := Matrix.mem_unitaryGroup_iff.mp hU_R
  have hN_gram : Nᴴ * N = Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] := by
    dsimp only [N]
    rw [Matrix.conjTranspose_mul]
    calc U_Rᴴ * Mᴴ * (M * U_R)
        = star U_R * H * U_R := by simp only [H, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = (star U_R * U_R) * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] * (star U_R * U_R) := by
            rw [hH_eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] := by
            rw [hU_R_star_mul, Matrix.one_mul, Matrix.mul_one]
  have hcol0 : star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0 = (σ₀ : ℂ) := by
    have := congrFun (congrFun hN_gram 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hcol1 : star (N 0 1) * N 0 1 + star (N 1 1) * N 1 1 = (σ₁ : ℂ) := by
    have := congrFun (congrFun hN_gram 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hcol01 : star (N 0 0) * N 0 1 + star (N 1 0) * N 1 1 = 0 := by
    have := congrFun (congrFun hN_gram 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hM_from_N : ∀ U_L : Mat2,
      U_L * Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] = N →
      M = U_L * Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)] * star U_R := by
    intro U_L hUL
    rw [hUL]
    dsimp only [N]
    rw [Matrix.mul_assoc, hU_R_mul_star, Matrix.mul_one]
  by_cases hs₁_zero : s₁ = 0
  · have hs₂_zero : s₂ = 0 := le_antisymm (le_trans hs₂₁ (le_of_eq hs₁_zero)) hs₂_nn
    have hσ₀_zero : σ₀ = 0 := by rw [← hs₁_sq, hs₁_zero, mul_zero]
    have hσ₁_zero : σ₁ = 0 := by rw [← hs₂_sq, hs₂_zero, mul_zero]
    have hN0 : N = 0 := by
      have hc0_re : Complex.normSq (N 0 0) + Complex.normSq (N 1 0) = 0 := by
        have h0c := hcol0
        rw [star_mul_eq_normSq, star_mul_eq_normSq, hσ₀_zero] at h0c
        simpa using congrArg Complex.re h0c
      have hc1_re : Complex.normSq (N 0 1) + Complex.normSq (N 1 1) = 0 := by
        have h1c := hcol1
        rw [star_mul_eq_normSq, star_mul_eq_normSq, hσ₁_zero] at h1c
        simpa using congrArg Complex.re h1c
      have hN00 : N 0 0 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc0_re, Complex.normSq_nonneg (N 0 0), Complex.normSq_nonneg (N 1 0)])
      have hN10 : N 1 0 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc0_re, Complex.normSq_nonneg (N 0 0), Complex.normSq_nonneg (N 1 0)])
      have hN01 : N 0 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      have hN11 : N 1 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, hN00, hN01, hN10, hN11]
    refine ⟨1, U_R, s₁, s₂, Submonoid.one_mem _, hU_R, hs₂_nn, hs₂₁, hM_from_N 1 ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, hs₁_zero, hs₂_zero, hN0]
  · have hs₁C : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₁_zero
    by_cases hs₂_zero : s₂ = 0
    · have hσ₁_zero : σ₁ = 0 := by rw [← hs₂_sq, hs₂_zero, mul_zero]
      have hc1_re : Complex.normSq (N 0 1) + Complex.normSq (N 1 1) = 0 := by
        have h1c := hcol1
        rw [star_mul_eq_normSq, star_mul_eq_normSq, hσ₁_zero] at h1c
        simpa using congrArg Complex.re h1c
      have hN01 : N 0 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      have hN11 : N 1 1 = 0 := Complex.normSq_eq_zero.mp
        (by nlinarith [hc1_re, Complex.normSq_nonneg (N 0 1), Complex.normSq_nonneg (N 1 1)])
      let u00 : ℂ := N 0 0 / (s₁ : ℂ)
      let u10 : ℂ := N 1 0 / (s₁ : ℂ)
      let U_L : Mat2 := !![u00, -star u10; u10, star u00]
      have hsqC : (s₁ : ℂ) * (s₁ : ℂ) = (σ₀ : ℂ) := by exact_mod_cast hs₁_sq
      have hu_norm : star u00 * u00 + star u10 * u10 = 1 := by
        dsimp only [u00, u10]
        calc star (N 0 0 / (s₁ : ℂ)) * (N 0 0 / (s₁ : ℂ)) +
              star (N 1 0 / (s₁ : ℂ)) * (N 1 0 / (s₁ : ℂ))
            = (star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0) / ((s₁ : ℂ) * (s₁ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₁C]
          _ = 1 := by rw [hcol0, hsqC, div_self (by rw [← hsqC]; exact mul_ne_zero hs₁C hs₁C)]
      have hUL_unit : U_L ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U_L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
        · simpa only [Complex.star_def] using hu_norm
        · ring
        · ring
        · calc u10 * (starRingEnd ℂ) u10 + u00 * (starRingEnd ℂ) u00
              = (starRingEnd ℂ) u00 * u00 + (starRingEnd ℂ) u10 * u10 := by ring
            _ = star u00 * u00 + star u10 * u10 := by simp only [Complex.star_def]
            _ = 1 := hu_norm
      refine ⟨U_L, U_R, s₁, s₂, hUL_unit, hU_R, hs₂_nn, hs₂₁, hM_from_N U_L ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U_L, u00, u10, hs₂_zero, hN01, hN11, div_mul_cancel₀ _ hs₁C]
    · have hs₂C : (s₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₂_zero
      let u00 : ℂ := N 0 0 / (s₁ : ℂ)
      let u10 : ℂ := N 1 0 / (s₁ : ℂ)
      let u01 : ℂ := N 0 1 / (s₂ : ℂ)
      let u11 : ℂ := N 1 1 / (s₂ : ℂ)
      let U_L : Mat2 := !![u00, u01; u10, u11]
      have hsq1C : (s₁ : ℂ) * (s₁ : ℂ) = (σ₀ : ℂ) := by exact_mod_cast hs₁_sq
      have hsq2C : (s₂ : ℂ) * (s₂ : ℂ) = (σ₁ : ℂ) := by exact_mod_cast hs₂_sq
      have hu0_norm : star u00 * u00 + star u10 * u10 = 1 := by
        dsimp only [u00, u10]
        calc star (N 0 0 / (s₁ : ℂ)) * (N 0 0 / (s₁ : ℂ)) +
              star (N 1 0 / (s₁ : ℂ)) * (N 1 0 / (s₁ : ℂ))
            = (star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0) / ((s₁ : ℂ) * (s₁ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₁C]
          _ = 1 := by rw [hcol0, hsq1C, div_self (by rw [← hsq1C]; exact mul_ne_zero hs₁C hs₁C)]
      have hu1_norm : star u01 * u01 + star u11 * u11 = 1 := by
        dsimp only [u01, u11]
        calc star (N 0 1 / (s₂ : ℂ)) * (N 0 1 / (s₂ : ℂ)) +
              star (N 1 1 / (s₂ : ℂ)) * (N 1 1 / (s₂ : ℂ))
            = (star (N 0 1) * N 0 1 + star (N 1 1) * N 1 1) / ((s₂ : ℂ) * (s₂ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₂C]
          _ = 1 := by rw [hcol1, hsq2C, div_self (by rw [← hsq2C]; exact mul_ne_zero hs₂C hs₂C)]
      have hu01_orth : star u00 * u01 + star u10 * u11 = 0 := by
        dsimp only [u00, u10, u01, u11]
        calc star (N 0 0 / (s₁ : ℂ)) * (N 0 1 / (s₂ : ℂ)) +
              star (N 1 0 / (s₁ : ℂ)) * (N 1 1 / (s₂ : ℂ))
            = (star (N 0 0) * N 0 1 + star (N 1 0) * N 1 1) / ((s₁ : ℂ) * (s₂ : ℂ)) := by
                simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hs₁C, hs₂C]
          _ = 0 := by rw [hcol01, zero_div]
      have hu10_orth : star u01 * u00 + star u11 * u10 = 0 := by
        have := congrArg star hu01_orth
        simpa only [star_add, star_mul, star_star, star_zero] using this
      have hUL_unit : U_L ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U_L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
        · exact hu0_norm
        · exact hu01_orth
        · exact hu10_orth
        · exact hu1_norm
      refine ⟨U_L, U_R, s₁, s₂, hUL_unit, hU_R, hs₂_nn, hs₂₁, hM_from_N U_L ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U_L, u00, u10, u01, u11, div_mul_cancel₀ _ hs₁C, div_mul_cancel₀ _ hs₂C]

/-! ## Section 3: Normalized `(3+1)` Bell-Schur Positivity & Exact Determinant Ring Identity -/

private def tildeN (a b₁ b₂ : ℝ) (p q z : ℂ) : Mat3 :=
  !![(a : ℂ), p, q;
     star p, (b₁ : ℂ), z;
     star q, star z, (b₂ : ℂ)]

private def sigmaMinus (a b₁ b₂ r : ℝ) (p q z : ℂ) : Mat4 :=
  !![((a - r : ℝ) : ℂ), star p, q, z;
     p, (b₁ : ℂ), ((-(a + 1) : ℝ) : ℂ), -star p;
     star q, ((-(a + 1) : ℝ) : ℂ), (b₂ : ℂ), -q;
     star z, -p, -star q, ((a - r⁻¹ : ℝ) : ℂ)]

private def sigmaPlus (a b₁ b₂ r : ℝ) (p q z : ℂ) : Mat4 :=
  !![((a + r : ℝ) : ℂ), star p, q, z;
     p, (b₁ : ℂ), ((-(a - 1) : ℝ) : ℂ), -star p;
     star q, ((-(a - 1) : ℝ) : ℂ), (b₂ : ℂ), -q;
     star z, -p, -star q, ((a + r⁻¹ : ℝ) : ℂ)]

private lemma sigmaPlus_isHermitian (a b₁ b₂ r : ℝ) (p q z : ℂ) :
    (sigmaPlus a b₁ b₂ r p q z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaPlus]

private lemma posSemidef_det_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    0 ≤ M.det.re ∧ M.det = ((M.det.re : ℝ) : ℂ) := by
  have hdet := hM.isHermitian.det_eq_prod_eigenvalues
  have hprod_nn : 0 ≤ ∏ i : ι, hM.isHermitian.eigenvalues i :=
    Finset.prod_nonneg fun i _ => hM.eigenvalues_nonneg i
  have hcast : M.det = ((∏ i : ι, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hdet]
    simp
  have hre : M.det.re = ∏ i : ι, hM.isHermitian.eigenvalues i := by
    rw [hcast, Complex.ofReal_re]
  exact ⟨hre ▸ hprod_nn, hre.symm ▸ hcast⟩

private lemma det3_eq (M : Mat3) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  have s0 : M.submatrix Fin.succ ((0 : Fin 3).succAbove) = !![M 1 1, M 1 2; M 2 1, M 2 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have s1 : M.submatrix Fin.succ ((1 : Fin 3).succAbove) = !![M 1 0, M 1 2; M 2 0, M 2 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have s2 : M.submatrix Fin.succ ((2 : Fin 3).succAbove) = !![M 1 0, M 1 1; M 2 0, M 2 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [s0, s1, s2, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  have p0 : ((-1 : ℂ) ^ ((0 : Fin 3) : ℕ)) = 1 := by norm_num
  have p1 : ((-1 : ℂ) ^ ((1 : Fin 3) : ℕ)) = -1 := by norm_num
  have p2 : ((-1 : ℂ) ^ ((2 : Fin 3) : ℕ)) = 1 := by norm_num
  rw [p0, p1, p2]
  dsimp
  ring

private lemma det4_eq (M : Mat4) :
    M.det =
      M 0 0 * (!![M 1 1, M 1 2, M 1 3; M 2 1, M 2 2, M 2 3; M 3 1, M 3 2, M 3 3] : Mat3).det -
      M 0 1 * (!![M 1 0, M 1 2, M 1 3; M 2 0, M 2 2, M 2 3; M 3 0, M 3 2, M 3 3] : Mat3).det +
      M 0 2 * (!![M 1 0, M 1 1, M 1 3; M 2 0, M 2 1, M 2 3; M 3 0, M 3 1, M 3 3] : Mat3).det -
      M 0 3 * (!![M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2; M 3 0, M 3 1, M 3 2] : Mat3).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have s0 : M.submatrix Fin.succ ((0 : Fin 4).succAbove) =
      !![M 1 1, M 1 2, M 1 3; M 2 1, M 2 2, M 2 3; M 3 1, M 3 2, M 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have s1 : M.submatrix Fin.succ ((1 : Fin 4).succAbove) =
      !![M 1 0, M 1 2, M 1 3; M 2 0, M 2 2, M 2 3; M 3 0, M 3 2, M 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have s2 : M.submatrix Fin.succ ((2 : Fin 4).succAbove) =
      !![M 1 0, M 1 1, M 1 3; M 2 0, M 2 1, M 2 3; M 3 0, M 3 1, M 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have s3 : M.submatrix Fin.succ ((3 : Fin 4).succAbove) =
      !![M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2; M 3 0, M 3 1, M 3 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [s0, s1, s2, s3]
  have p0 : ((-1 : ℂ) ^ ((0 : Fin 4) : ℕ)) = 1 := by norm_num
  have p1 : ((-1 : ℂ) ^ ((1 : Fin 4) : ℕ)) = -1 := by norm_num
  have p2 : ((-1 : ℂ) ^ ((2 : Fin 4) : ℕ)) = 1 := by norm_num
  have p3 : ((-1 : ℂ) ^ ((3 : Fin 4) : ℕ)) = -1 := by norm_num
  rw [p0, p1, p2, p3]
  ring

/-- Exact degree-4 polynomial determinant identity relating $\widehat{\Sigma}_+$,
$\widehat{\Sigma}_-$, and $\widetilde{N}$ over $\mathbb{C}$ (proved purely by `ring`). -/
private lemma det_sigmaPlus_complex_identity (a b₁ b₂ r : ℝ) (hr : r ≠ 0) (p q z : ℂ) :
    (r : ℂ) * ((sigmaPlus a b₁ b₂ r p q z).det - (sigmaMinus a b₁ b₂ r p q z).det -
        4 * (tildeN a b₁ b₂ p q z).det) =
      (((r - 1) ^ 2 : ℝ) : ℂ) *
        (((2 * a * (b₁ * b₂ - a ^ 2 - 1) : ℝ) : ℂ) -
          2 * (b₂ : ℂ) * (star p * p) - 2 * (b₁ : ℂ) * (star q * q) -
          2 * (a : ℂ) * (p * q + star p * star q)) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hrinv : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrC
  rw [det4_eq (sigmaPlus a b₁ b₂ r p q z), det4_eq (sigmaMinus a b₁ b₂ r p q z),
    det3_eq (tildeN a b₁ b₂ p q z)]
  simp only [det3_eq]
  dsimp [sigmaPlus, sigmaMinus, tildeN]
  push_cast
  linear_combination (norm := ring)
    (2 * (a : ℂ) * ((b₁ : ℂ) * (b₂ : ℂ) - (a : ℂ) ^ 2 - 1) -
      2 * (b₂ : ℂ) * ((starRingEnd ℂ) p * p) - 2 * (b₁ : ℂ) * ((starRingEnd ℂ) q * q) -
      2 * (a : ℂ) * (p * q + (starRingEnd ℂ) p * (starRingEnd ℂ) q) +
      4 * (a : ℂ) * (r : ℂ)) * hrinv

private lemma det_sigmaPlus_re_identity (a b₁ b₂ r : ℝ) (hr : r ≠ 0) (p q z : ℂ) :
    r * ((sigmaPlus a b₁ b₂ r p q z).det.re - (sigmaMinus a b₁ b₂ r p q z).det.re -
        4 * (tildeN a b₁ b₂ p q z).det.re) =
      (r - 1) ^ 2 *
        (2 * a * (b₁ * b₂ - a ^ 2 - 1) -
          2 * b₂ * Complex.normSq p - 2 * b₁ * Complex.normSq q -
          4 * a * (p * q).re) := by
  have hre := congrArg Complex.re (det_sigmaPlus_complex_identity a b₁ b₂ r hr p q z)
  have hpq : (p * q + star p * star q).re = 2 * (p * q).re := by
    have hs : star p * star q = star (p * q) := by rw [star_mul, mul_comm]
    rw [hs, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  rw [star_mul_eq_normSq, star_mul_eq_normSq] at hre
  have h1 : ((r : ℂ) * ((sigmaPlus a b₁ b₂ r p q z).det - (sigmaMinus a b₁ b₂ r p q z).det -
      4 * (tildeN a b₁ b₂ p q z).det)).re =
      r * ((sigmaPlus a b₁ b₂ r p q z).det.re - (sigmaMinus a b₁ b₂ r p q z).det.re -
      4 * (tildeN a b₁ b₂ p q z).det.re) := by
    simp [Complex.mul_re, Complex.sub_re]
  have h2 : ((((r - 1) ^ 2 : ℝ) : ℂ) *
      (((2 * a * (b₁ * b₂ - a ^ 2 - 1) : ℝ) : ℂ) -
        2 * (b₂ : ℂ) * (Complex.normSq p : ℂ) - 2 * (b₁ : ℂ) * (Complex.normSq q : ℂ) -
        2 * (a : ℂ) * (p * q + star p * star q))).re =
      (r - 1) ^ 2 *
        (2 * a * (b₁ * b₂ - a ^ 2 - 1) -
          2 * b₂ * Complex.normSq p - 2 * b₁ * Complex.normSq q -
          4 * a * (p * q).re) := by
    have hsub : (((2 * a * (b₁ * b₂ - a ^ 2 - 1) : ℝ) : ℂ) -
        2 * (b₂ : ℂ) * (Complex.normSq p : ℂ) - 2 * (b₁ : ℂ) * (Complex.normSq q : ℂ) -
        2 * (a : ℂ) * (p * q + star p * star q)).re =
        2 * a * (b₁ * b₂ - a ^ 2 - 1) -
          2 * b₂ * Complex.normSq p - 2 * b₁ * Complex.normSq q -
          4 * a * (p * q).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hpq, zero_mul, mul_zero,
        add_zero, sub_zero]
      ring
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsub]
  linarith [hre, h1, h2]

private lemma det_sigmaPlus_nonneg {a b₁ b₂ r : ℝ} (hr : 0 < r) {p q z : ℂ}
    (hN : (tildeN a b₁ b₂ p q z).PosSemidef)
    (hSm : (sigmaMinus a b₁ b₂ r p q z).PosSemidef) :
    0 ≤ (sigmaPlus a b₁ b₂ r p q z).det.re := by
  have hd0 : 0 ≤ a - r := by
    simpa [sigmaMinus] using (Complex.nonneg_iff.mp (hSm.diag_nonneg (i := 0))).1
  have hd3 : 0 ≤ a - r⁻¹ := by
    simpa [sigmaMinus] using (Complex.nonneg_iff.mp (hSm.diag_nonneg (i := 3))).1
  have hb₁ : 0 ≤ b₁ := by
    simpa [sigmaMinus] using (Complex.nonneg_iff.mp (hSm.diag_nonneg (i := 1))).1
  have hb₂ : 0 ≤ b₂ := by
    simpa [sigmaMinus] using (Complex.nonneg_iff.mp (hSm.diag_nonneg (i := 2))).1
  have h12 : 0 ≤ b₁ * b₂ - (a + 1) ^ 2 := by
    have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![1, 2])).1
    have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![1, 2] ![1, 2]).det =
        ((b₁ * b₂ - (a + 1) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      dsimp [sigmaMinus]
      push_cast
      ring
    rw [heval, Complex.ofReal_re] at hm
    exact hm
  have hpq_re_Id : (p * q + star p * star q).re = 2 * (p * q).re := by
    have hs : star p * star q = star (p * q) := by rw [star_mul, mul_comm]
    rw [hs, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hR_minor : ∃ R : ℝ, 1 ≤ R ∧ R ≤ a ∧
      Complex.normSq p ≤ (a - R) * b₁ ∧
      Complex.normSq q ≤ (a - R) * b₂ ∧
      0 ≤ (a - R) * (b₁ * b₂ - (a + 1) ^ 2) -
        b₂ * Complex.normSq p - b₁ * Complex.normSq q - 2 * (a + 1) * (p * q).re := by
    by_cases hr1 : 1 ≤ r
    · refine ⟨r, hr1, by linarith, ?_, ?_, ?_⟩
      · have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![0, 1])).1
        have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![0, 1] ![0, 1]).det =
            (((a - r) * b₁ - Complex.normSq p : ℝ) : ℂ) := by
          have hp2 : (starRingEnd ℂ) p * p = (Complex.normSq p : ℂ) := conj_mul_eq_normSq p
          rw [Matrix.det_fin_two]
          dsimp [sigmaMinus]
          push_cast
          linear_combination -hp2
        rw [heval, Complex.ofReal_re] at hm; linarith
      · have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![0, 2])).1
        have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![0, 2] ![0, 2]).det =
            (((a - r) * b₂ - Complex.normSq q : ℝ) : ℂ) := by
          have hq2 : q * (starRingEnd ℂ) q = (Complex.normSq q : ℂ) := Complex.mul_conj q
          rw [Matrix.det_fin_two]
          dsimp [sigmaMinus]
          push_cast
          linear_combination -hq2
        rw [heval, Complex.ofReal_re] at hm; linarith
      · have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![0, 1, 2])).1
        have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![0, 1, 2] ![0, 1, 2]).det =
            (((a - r) * (b₁ * b₂ - (a + 1) ^ 2) -
              b₂ * Complex.normSq p - b₁ * Complex.normSq q : ℝ) : ℂ) -
              ((a + 1 : ℝ) : ℂ) * (p * q + star p * star q) := by
          have hp2 : (starRingEnd ℂ) p * p = (Complex.normSq p : ℂ) := conj_mul_eq_normSq p
          have hq2 : q * (starRingEnd ℂ) q = (Complex.normSq q : ℂ) := Complex.mul_conj q
          rw [det3_eq]
          dsimp [sigmaMinus]
          push_cast
          linear_combination -((b₂ : ℂ)) * hp2 - ((b₁ : ℂ)) * hq2
        have hre_eval : ((((a - r) * (b₁ * b₂ - (a + 1) ^ 2) -
            b₂ * Complex.normSq p - b₁ * Complex.normSq q : ℝ) : ℂ) -
            ((a + 1 : ℝ) : ℂ) * (p * q + star p * star q)).re =
            (a - r) * (b₁ * b₂ - (a + 1) ^ 2) -
              b₂ * Complex.normSq p - b₁ * Complex.normSq q - 2 * (a + 1) * (p * q).re := by
          rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hpq_re_Id]
          ring
        rw [heval] at hm
        linarith
    · push Not at hr1
      have hrinv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1.le
      refine ⟨r⁻¹, hrinv1, by linarith, ?_, ?_, ?_⟩
      · have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![3, 1])).1
        have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![3, 1] ![3, 1]).det =
            (((a - r⁻¹) * b₁ - Complex.normSq p : ℝ) : ℂ) := by
          have hp2 : p * (starRingEnd ℂ) p = (Complex.normSq p : ℂ) := Complex.mul_conj p
          rw [Matrix.det_fin_two]
          dsimp [sigmaMinus]
          push_cast
          linear_combination -hp2
        rw [heval, Complex.ofReal_re] at hm; linarith
      · have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![3, 2])).1
        have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![3, 2] ![3, 2]).det =
            (((a - r⁻¹) * b₂ - Complex.normSq q : ℝ) : ℂ) := by
          have hq2 : (starRingEnd ℂ) q * q = (Complex.normSq q : ℂ) := conj_mul_eq_normSq q
          rw [Matrix.det_fin_two]
          dsimp [sigmaMinus]
          push_cast
          linear_combination -hq2
        rw [heval, Complex.ofReal_re] at hm; linarith
      · have hm := (posSemidef_det_re_nonneg (hSm.submatrix ![3, 1, 2])).1
        have heval : ((sigmaMinus a b₁ b₂ r p q z).submatrix ![3, 1, 2] ![3, 1, 2]).det =
            (((a - r⁻¹) * (b₁ * b₂ - (a + 1) ^ 2) -
              b₂ * Complex.normSq p - b₁ * Complex.normSq q : ℝ) : ℂ) -
              ((a + 1 : ℝ) : ℂ) * (p * q + star p * star q) := by
          have hp2 : p * (starRingEnd ℂ) p = (Complex.normSq p : ℂ) := Complex.mul_conj p
          have hq2 : (starRingEnd ℂ) q * q = (Complex.normSq q : ℂ) := conj_mul_eq_normSq q
          rw [det3_eq]
          dsimp [sigmaMinus]
          push_cast
          linear_combination -((b₂ : ℂ)) * hp2 - ((b₁ : ℂ)) * hq2
        have hre_eval : ((((a - r⁻¹) * (b₁ * b₂ - (a + 1) ^ 2) -
            b₂ * Complex.normSq p - b₁ * Complex.normSq q : ℝ) : ℂ) -
            ((a + 1 : ℝ) : ℂ) * (p * q + star p * star q)).re =
            (a - r⁻¹) * (b₁ * b₂ - (a + 1) ^ 2) -
              b₂ * Complex.normSq p - b₁ * Complex.normSq q - 2 * (a + 1) * (p * q).re := by
          rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hpq_re_Id]
          ring
        rw [heval] at hm
        linarith
  obtain ⟨R, hR1, hRa, hp_bd, hq_bd, hM3⟩ := hR_minor
  have ha1 : 1 ≤ a := le_trans hR1 hRa
  let t : ℝ := Real.sqrt (b₁ * b₂)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = b₁ * b₂ := Real.sq_sqrt (mul_nonneg hb₁ hb₂)
  have ht_ge : a + 1 ≤ t := by
    have hsq_le : (a + 1) ^ 2 ≤ t ^ 2 := by linarith
    nlinarith [ht_nn, ha1]
  have hp_le1 : Complex.normSq p ≤ (a - 1) * b₁ :=
    le_trans hp_bd (mul_le_mul_of_nonneg_right (by linarith) hb₁)
  have hq_le1 : Complex.normSq q ≤ (a - 1) * b₂ :=
    le_trans hq_bd (mul_le_mul_of_nonneg_right (by linarith) hb₂)
  have hpq_sq : ((p * q).re) ^ 2 ≤ ((a - 1) * t) ^ 2 := by
    have h1 : ((p * q).re) ^ 2 ≤ Complex.normSq (p * q) := by
      simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg (p * q).im]
    rw [Complex.normSq_mul] at h1
    have h2 : Complex.normSq p * Complex.normSq q ≤ ((a - 1) * b₁) * ((a - 1) * b₂) :=
      mul_le_mul hp_le1 hq_le1 (Complex.normSq_nonneg q) (mul_nonneg (by linarith) hb₁)
    have h3 : ((a - 1) * b₁) * ((a - 1) * b₂) = ((a - 1) * t) ^ 2 := by
      nlinarith [ht_sq]
    linarith
  have hpq_low : -((a - 1) * t) ≤ (p * q).re := by
    have hat_nn : 0 ≤ (a - 1) * t := mul_nonneg (by linarith) ht_nn
    nlinarith [hpq_sq, hat_nn]
  have hM3_1 : 0 ≤ (a - 1) * (b₁ * b₂ - (a + 1) ^ 2) -
      b₂ * Complex.normSq p - b₁ * Complex.normSq q - 2 * (a + 1) * (p * q).re := by
    have hstep : (a - R) * (b₁ * b₂ - (a + 1) ^ 2) ≤ (a - 1) * (b₁ * b₂ - (a + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h12
    linarith
  have hBracket : 0 ≤ 2 * a * (b₁ * b₂ - a ^ 2 - 1) -
      2 * b₂ * Complex.normSq p - 2 * b₁ * Complex.normSq q - 4 * a * (p * q).re := by
    have hgap : 2 ≤ t - (a - 1) := by linarith
    have hgap_sq : 4 ≤ (t - (a - 1)) ^ 2 := by nlinarith
    nlinarith [hM3_1, ht_sq, hpq_low, hgap_sq]
  have hDetSm : 0 ≤ (sigmaMinus a b₁ b₂ r p q z).det.re := (posSemidef_det_re_nonneg hSm).1
  have hDetN : 0 ≤ (tildeN a b₁ b₂ p q z).det.re := (posSemidef_det_re_nonneg hN).1
  have hId := det_sigmaPlus_re_identity a b₁ b₂ r hr.ne' p q z
  have hRhs : 0 ≤ (r - 1) ^ 2 *
      (2 * a * (b₁ * b₂ - a ^ 2 - 1) -
        2 * b₂ * Complex.normSq p - 2 * b₁ * Complex.normSq q - 4 * a * (p * q).re) :=
    mul_nonneg (sq_nonneg _) hBracket
  have hr_diff : 0 ≤ r * ((sigmaPlus a b₁ b₂ r p q z).det.re -
      (sigmaMinus a b₁ b₂ r p q z).det.re - 4 * (tildeN a b₁ b₂ p q z).det.re) := by
    rw [hId]; exact hRhs
  have hdiff : 0 ≤ (sigmaPlus a b₁ b₂ r p q z).det.re -
      (sigmaMinus a b₁ b₂ r p q z).det.re - 4 * (tildeN a b₁ b₂ p q z).det.re :=
    nonneg_of_mul_nonneg_right hr_diff hr
  linarith

/-! ### Explicit `3 × 3` Adjugate & `(3+1)` Bordered Completion of Squares -/

private def adj3 (T : Mat3) : Mat3 :=
  !![T 1 1 * T 2 2 - T 1 2 * T 2 1, -(T 0 1 * T 2 2 - T 0 2 * T 2 1), T 0 1 * T 1 2 - T 0 2 * T 1 1;
     -(T 1 0 * T 2 2 - T 1 2 * T 2 0), T 0 0 * T 2 2 - T 0 2 * T 2 0, -(T 0 0 * T 1 2 - T 0 2 * T 1 0);
     T 1 0 * T 2 1 - T 1 1 * T 2 0, -(T 0 0 * T 2 1 - T 0 1 * T 2 0), T 0 0 * T 1 1 - T 0 1 * T 1 0]

private lemma mul_adj3 (T : Mat3) : T * adj3 T = T.det • (1 : Mat3) := by
  rw [det3_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj3, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

private lemma adj3_mul (T : Mat3) : adj3 T * T = T.det • (1 : Mat3) := by
  rw [det3_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj3, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

private lemma adj3_isHermitian {T : Mat3} (hT : T.IsHermitian) : (adj3 T).IsHermitian := by
  have h : ∀ i j : Fin 3, star (T i j) = T j i := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT.eq j) i
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj3, Matrix.conjTranspose_apply, h] <;> ring

private lemma bordered_det_fin4 (H : Mat4) :
    let T : Mat3 := H.submatrix Fin.castSucc Fin.castSucc
    H.det = T.det * H 3 3 -
      ∑ i : Fin 3, ∑ j : Fin 3, H 3 i.castSucc * adj3 T i j * H j.castSucc 3 := by
  intro T
  rw [det4_eq H]
  simp only [det3_eq, Fin.sum_univ_three]
  simp [T, adj3]
  ring

private lemma bordered_schur_quadratic_fin4 {H : Mat4} (hH : H.IsHermitian) (x : Fin 4 → ℂ) :
    let T : Mat3 := H.submatrix Fin.castSucc Fin.castSucc
    let v : Fin 3 → ℂ := fun i => x i.castSucc
    let u : Fin 3 → ℂ := fun i => H i.castSucc 3
    let y : Fin 3 → ℂ := T.det • v + x 3 • (adj3 T *ᵥ u)
    star T.det * T.det * (star x ⬝ᵥ (H *ᵥ x)) =
      star y ⬝ᵥ (T *ᵥ y) + (star (x 3) * x 3) * star T.det * H.det := by
  intro T v u y
  have hT : T.IsHermitian := hH.submatrix Fin.castSucc
  have hTd_star : star T.det = T.det := by
    have := congrArg Matrix.det hT.eq
    simpa [Matrix.det_conjTranspose] using this
  have hA_herm : (adj3 T).IsHermitian := adj3_isHermitian hT
  have hTy : T *ᵥ y = T.det • (T *ᵥ v + x 3 • u) := by
    dsimp only [y]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      mul_adj3 T, Matrix.smul_mulVec, Matrix.one_mulVec, smul_add, smul_comm]
  have hHu : ∀ i : Fin 3, H 3 i.castSucc = star (u i) := fun i => by
    have := congrFun (congrFun hH.eq 3) i.castSucc
    simpa [u, Matrix.conjTranspose_apply] using this.symm
  have hHx : star x ⬝ᵥ (H *ᵥ x) =
      star v ⬝ᵥ (T *ᵥ v) + x 3 * (star v ⬝ᵥ u) + star (x 3) * (star u ⬝ᵥ v) +
        (star (x 3) * x 3) * H 3 3 := by
    have h30 : H 3 0 = (starRingEnd ℂ) (H 0 3) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 3) 0).symm
    have h31 : H 3 1 = (starRingEnd ℂ) (H 1 3) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 3) 1).symm
    have h32 : H 3 2 = (starRingEnd ℂ) (H 2 3) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 3) 2).symm
    simp [dotProduct, mulVec, T, v, u, Fin.sum_univ_four, Fin.sum_univ_three, h30, h31, h32]
    ring
  have hyAu : star (adj3 T *ᵥ u) ⬝ᵥ (T *ᵥ v) = T.det * (star u ⬝ᵥ v) := by
    calc star (adj3 T *ᵥ u) ⬝ᵥ (T *ᵥ v)
        = (star u ᵥ* (adj3 T)ᴴ) ⬝ᵥ (T *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ ((adj3 T)ᴴ *ᵥ (T *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ ((adj3 T * T) *ᵥ v) := by rw [hA_herm.eq, Matrix.mulVec_mulVec]
      _ = T.det * (star u ⬝ᵥ v) := by
            rw [adj3_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have huAu : star (adj3 T *ᵥ u) ⬝ᵥ u =
      ∑ i : Fin 3, ∑ j : Fin 3, H 3 i.castSucc * adj3 T i j * H j.castSucc 3 := by
    calc star (adj3 T *ᵥ u) ⬝ᵥ u
        = star u ⬝ᵥ ((adj3 T)ᴴ *ᵥ u) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ (adj3 T *ᵥ u) := by rw [hA_herm.eq]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, H 3 i.castSucc * adj3 T i j * H j.castSucc 3 := by
            simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, hHu, u]
            ring
  have hyTy : star y ⬝ᵥ (T *ᵥ y) =
      (T.det * T.det) * (star v ⬝ᵥ (T *ᵥ v) + x 3 * (star v ⬝ᵥ u) + star (x 3) * (star u ⬝ᵥ v)) +
        (star (x 3) * x 3) * T.det * (star (adj3 T *ᵥ u) ⬝ᵥ u) := by
    rw [hTy]
    dsimp only [y]
    rw [star_add, star_smul, star_smul, hTd_star, dotProduct_smul, add_dotProduct,
      dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hyAu]
    simp only [smul_eq_mul]
    ring
  rw [hTd_star, hHx, hyTy, bordered_det_fin4 H, huAu]
  ring

private lemma posSemidef_of_topLeft3_strict_and_det_nonneg {H : Mat4}
    (hH : H.IsHermitian) (hDet : 0 ≤ H.det.re)
    (hT_strict : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ ((H.submatrix Fin.castSucc Fin.castSucc) *ᵥ v)).re) :
    H.PosSemidef := by
  let T : Mat3 := H.submatrix Fin.castSucc Fin.castSucc
  have hT_herm : T.IsHermitian := hH.submatrix Fin.castSucc
  have hT_psd : T.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hT_herm fun v => ?_
    have him : (star v ⬝ᵥ (T *ᵥ v)).im = 0 := by
      have hself : star (star v ⬝ᵥ (T *ᵥ v)) = star v ⬝ᵥ (T *ᵥ v) := by
        have h : ∀ i j : Fin 3, (starRingEnd ℂ) (T i j) = T j i := fun i j => by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT_herm.eq j) i
        simp [dotProduct, mulVec, Fin.sum_univ_three, h]
        ring
      have := congrArg Complex.im hself
      simp at this
      linarith
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact (hT_strict v hv).le
  have hT_ev_pos : ∀ i : Fin 3, 0 < hT_herm.eigenvalues i := by
    intro i
    let U3 : Mat3 := (hT_herm.eigenvectorUnitary : Mat3)
    have hU3 : U3 ∈ Matrix.unitaryGroup (Fin 3) ℂ := hT_herm.eigenvectorUnitary.property
    let vi : Fin 3 → ℂ := fun p => U3 p i
    have hv_norm : star vi ⬝ᵥ vi = 1 := by simpa using unitary_col_dot hU3 i i
    have hv_ne : vi ≠ 0 := by
      intro h0; simp [h0] at hv_norm
    have hspec3 : T = U3 * Matrix.diagonal (fun k => ((hT_herm.eigenvalues k : ℝ) : ℂ)) * star U3 := by
      simpa [U3, Unitary.conjStarAlgAut_apply, Function.comp_def] using hT_herm.spectral_theorem
    have hTvi : T *ᵥ vi = ((hT_herm.eigenvalues i : ℝ) : ℂ) • vi := by
      conv_lhs => rw [hspec3]
      exact unitary_diag_mulVec_col hU3 _ i
    have hpos := hT_strict vi hv_ne
    rw [hTvi, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re] at hpos
    exact hpos
  have hdT_pos : 0 < T.det.re := by
    have hdet := hT_herm.det_eq_prod_eigenvalues
    have hcast : (∏ i : Fin 3, (RCLike.ofReal (hT_herm.eigenvalues i) : ℂ)) =
        ((∏ i : Fin 3, hT_herm.eigenvalues i : ℝ) : ℂ) := by simp
    rw [hdet, hcast, Complex.ofReal_re]
    exact Finset.prod_pos fun i _ => hT_ev_pos i
  have hdT_eq : T.det = ((T.det.re : ℝ) : ℂ) := (posSemidef_det_re_nonneg hT_psd).2
  have hdH_eq : H.det = ((H.det.re : ℝ) : ℂ) := by
    have hself : star H.det = H.det := by
      have := congrArg Matrix.det hH.eq
      simpa [Matrix.det_conjTranspose] using this
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hself
      simp at him
      simp only [Complex.ofReal_im]
      linarith
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  have hId := bordered_schur_quadratic_fin4 hH x
  dsimp only at hId
  let v : Fin 3 → ℂ := fun i => x i.castSucc
  let u : Fin 3 → ℂ := fun i => H i.castSucc 3
  let y : Fin 3 → ℂ := T.det • v + x 3 • (adj3 T *ᵥ u)
  have hy_nn : 0 ≤ star y ⬝ᵥ (T *ᵥ y) := hT_psd.dotProduct_mulVec_nonneg y
  have hy_re := (Complex.nonneg_iff.mp hy_nn).1
  have hy_im := (Complex.nonneg_iff.mp hy_nn).2
  have htail_eq : (star (x 3) * x 3) * star T.det * H.det =
      ((Complex.normSq (x 3) * T.det.re * H.det.re : ℝ) : ℂ) := by
    rw [star_mul_eq_normSq, hdT_eq, hdH_eq]
    simp
  have hrhs_eq : star y ⬝ᵥ (T *ᵥ y) + (star (x 3) * x 3) * star T.det * H.det =
      (((star y ⬝ᵥ (T *ᵥ y)).re + Complex.normSq (x 3) * T.det.re * H.det.re : ℝ) : ℂ) := by
    rw [htail_eq]
    apply Complex.ext
    · simp
    · simp [← hy_im]
  have hlhs_eq : star T.det * T.det * (star x ⬝ᵥ (H *ᵥ x)) =
      (((T.det.re ^ 2 : ℝ) : ℂ)) * (star x ⬝ᵥ (H *ᵥ x)) := by
    rw [hdT_eq]
    simp [sq]
  rw [hlhs_eq, hrhs_eq] at hId
  have hd2_pos : 0 < T.det.re ^ 2 := sq_pos_of_pos hdT_pos
  have hd2_ne : ((T.det.re ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd2_pos.ne'
  have hx_eq : star x ⬝ᵥ (H *ᵥ x) =
      ((((star y ⬝ᵥ (T *ᵥ y)).re + Complex.normSq (x 3) * T.det.re * H.det.re) /
        (T.det.re ^ 2) : ℝ) : ℂ) := by
    have hdiv : (((T.det.re ^ 2 : ℝ) : ℂ)) *
        ((((star y ⬝ᵥ (T *ᵥ y)).re + Complex.normSq (x 3) * T.det.re * H.det.re) /
          (T.det.re ^ 2) : ℝ) : ℂ) =
        (((star y ⬝ᵥ (T *ᵥ y)).re + Complex.normSq (x 3) * T.det.re * H.det.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact mul_div_cancel₀ _ hd2_ne
    exact mul_left_cancel₀ hd2_ne (hId.trans hdiv.symm)
  rw [hx_eq]
  apply Complex.zero_le_real.mpr
  apply div_nonneg _ hd2_pos.le
  have hterm2 : 0 ≤ Complex.normSq (x 3) * T.det.re * H.det.re :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) hdT_pos.le) hDet
  linarith

private def invSqrt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private lemma invSqrt2_sq : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, h2]
  simpa [invSqrt2] using congrArg Complex.ofReal hr

private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

private lemma conj_invSqrt2 : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

/-- Partial-Bell unitary placing $\{|00\rangle, |11\rangle, |\Psi^+\rangle\}$ in columns `0, 1, 2`
and $|\Psi^-\rangle$ in column `3`. -/
private def bellOrderUnitary : Mat4 :=
  !![(1 : ℂ), 0, 0, 0;
     0, 0, invSqrt2, invSqrt2;
     0, 0, invSqrt2, -invSqrt2;
     0, 1, 0, 0]

private lemma bellOrderUnitary_conjTranspose_mul :
    bellOrderUnitaryᴴ * bellOrderUnitary = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellOrderUnitary, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrt2, invSqrt2_sq] <;>
    norm_num

private lemma bellOrderUnitary_mul_conjTranspose :
    bellOrderUnitary * bellOrderUnitaryᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellOrderUnitary, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrt2, invSqrt2_sq] <;>
    norm_num

private lemma sigmaPlus_posSemidef {a b₁ b₂ r : ℝ} (hr : 0 < r) {p q z : ℂ}
    (hN : (tildeN a b₁ b₂ p q z).PosSemidef)
    (hSm : (sigmaMinus a b₁ b₂ r p q z).PosSemidef) :
    (sigmaPlus a b₁ b₂ r p q z).PosSemidef := by
  let U : Mat4 := bellOrderUnitary
  let H_minus : Mat4 := Uᴴ * sigmaMinus a b₁ b₂ r p q z * U
  let H_plus : Mat4 := Uᴴ * sigmaPlus a b₁ b₂ r p q z * U
  have hHm_psd : H_minus.PosSemidef := by
    have := hSm.mul_mul_conjTranspose_same (Uᴴ)
    simpa [H_minus, Matrix.conjTranspose_conjTranspose] using this
  have hHp_herm : H_plus.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (sigmaPlus_isHermitian a b₁ b₂ r p q z).eq]
    simp only [H_plus, Matrix.mul_assoc]
  have hDet_eq : H_plus.det = (sigmaPlus a b₁ b₂ r p q z).det := by
    dsimp only [H_plus]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      bellOrderUnitary_conjTranspose_mul, Matrix.det_one, one_mul]
  have hDet_nn : 0 ≤ H_plus.det.re := by
    rw [hDet_eq]
    exact det_sigmaPlus_nonneg hr hN hSm
  have hDiff_top3 : H_plus.submatrix Fin.castSucc Fin.castSucc =
      H_minus.submatrix Fin.castSucc Fin.castSucc +
        Matrix.diagonal ![((2 * r : ℝ) : ℂ), ((2 * r⁻¹ : ℝ) : ℂ), (2 : ℂ)] := by
    have hDiff4 : H_plus - H_minus = Uᴴ * (sigmaPlus a b₁ b₂ r p q z - sigmaMinus a b₁ b₂ r p q z) * U := by
      dsimp only [H_plus, H_minus]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hSmSp : sigmaPlus a b₁ b₂ r p q z - sigmaMinus a b₁ b₂ r p q z =
        !![((2 * r : ℝ) : ℂ), 0, 0, 0;
           0, 0, 2, 0;
           0, 2, 0, 0;
           0, 0, 0, ((2 * r⁻¹ : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPlus, sigmaMinus] <;> ring
    ext i j
    have hij := congrFun (congrFun hDiff4 i.castSucc) j.castSucc
    rw [hSmSp] at hij
    have heval : (Uᴴ * !![((2 * r : ℝ) : ℂ), 0, 0, 0;
                           0, 0, 2, 0;
                           0, 2, 0, 0;
                           0, 0, 0, ((2 * r⁻¹ : ℝ) : ℂ)] * U) i.castSucc j.castSucc =
        Matrix.diagonal ![((2 * r : ℝ) : ℂ), ((2 * r⁻¹ : ℝ) : ℂ), (2 : ℂ)] i j := by
      fin_cases i <;> fin_cases j <;>
        simp [U, bellOrderUnitary, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrt2]
      ring_nf
      rw [show invSqrt2 ^ 2 = (2 : ℂ)⁻¹ by rw [sq, invSqrt2_sq]]
      norm_num
    rw [Matrix.sub_apply] at hij
    rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.submatrix_apply, ← heval, ← hij]
    ring
  have hT_strict : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ ((H_plus.submatrix Fin.castSucc Fin.castSucc) *ᵥ v)).re := by
    intro v hv
    rw [hDiff_top3, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have h1 : 0 ≤ (star v ⬝ᵥ ((H_minus.submatrix Fin.castSucc Fin.castSucc) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp ((hHm_psd.submatrix Fin.castSucc).dotProduct_mulVec_nonneg v)).1
    have h2_eq : (star v ⬝ᵥ
        (Matrix.diagonal ![((2 * r : ℝ) : ℂ), ((2 * r⁻¹ : ℝ) : ℂ), (2 : ℂ)] *ᵥ v)).re =
        2 * r * Complex.normSq (v 0) + 2 * r⁻¹ * Complex.normSq (v 1) + 2 * Complex.normSq (v 2) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hv0 : star (v 0) * (((2 * r : ℝ) : ℂ) * v 0) = ((2 * r * Complex.normSq (v 0) : ℝ) : ℂ) := by
        calc star (v 0) * (((2 * r : ℝ) : ℂ) * v 0) = ((2 * r : ℝ) : ℂ) * (star (v 0) * v 0) := by ring
          _ = ((2 * r * Complex.normSq (v 0) : ℝ) : ℂ) := by rw [star_mul_eq_normSq]; push_cast; ring
      have hv1 : star (v 1) * (((2 * r⁻¹ : ℝ) : ℂ) * v 1) = ((2 * r⁻¹ * Complex.normSq (v 1) : ℝ) : ℂ) := by
        calc star (v 1) * (((2 * r⁻¹ : ℝ) : ℂ) * v 1) = ((2 * r⁻¹ : ℝ) : ℂ) * (star (v 1) * v 1) := by ring
          _ = ((2 * r⁻¹ * Complex.normSq (v 1) : ℝ) : ℂ) := by rw [star_mul_eq_normSq]; push_cast; ring
      have hv2 : star (v 2) * ((2 : ℂ) * v 2) = ((2 * Complex.normSq (v 2) : ℝ) : ℂ) := by
        calc star (v 2) * ((2 : ℂ) * v 2) = (2 : ℂ) * (star (v 2) * v 2) := by ring
          _ = ((2 * Complex.normSq (v 2) : ℝ) : ℂ) := by rw [star_mul_eq_normSq]; push_cast; ring
      rw [hv0, hv1, hv2]
      simp [Complex.add_re]
    rw [h2_eq]
    have hsum_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2) := by
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := Complex.normSq_eq_zero.mp
        (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1), Complex.normSq_nonneg (v 2)])
      have h1' : v 1 = 0 := Complex.normSq_eq_zero.mp
        (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1), Complex.normSq_nonneg (v 2)])
      have h2' : v 2 = 0 := Complex.normSq_eq_zero.mp
        (by linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1), Complex.normSq_nonneg (v 2)])
      apply hv
      ext k; fin_cases k <;> simp [h0, h1', h2']
    have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr
    have hn0 : 0 ≤ Complex.normSq (v 0) := Complex.normSq_nonneg (v 0)
    have hn1 : 0 ≤ Complex.normSq (v 1) := Complex.normSq_nonneg (v 1)
    have hn2 : 0 ≤ Complex.normSq (v 2) := Complex.normSq_nonneg (v 2)
    by_cases hv0 : 0 < Complex.normSq (v 0)
    · nlinarith [mul_pos hr hv0, mul_nonneg hrinv_pos.le hn1]
    · by_cases hv1 : 0 < Complex.normSq (v 1)
      · nlinarith [mul_nonneg hr.le hn0, mul_pos hrinv_pos hv1]
      · have hv2 : 0 < Complex.normSq (v 2) := by linarith
        nlinarith [mul_nonneg hr.le hn0, mul_nonneg hrinv_pos.le hn1]
  have hHp_psd : H_plus.PosSemidef :=
    posSemidef_of_topLeft3_strict_and_det_nonneg hHp_herm hDet_nn hT_strict
  have hBack := hHp_psd.mul_mul_conjTranspose_same U
  have hCancel : U * H_plus * Uᴴ = sigmaPlus a b₁ b₂ r p q z := by
    dsimp only [H_plus]
    calc U * (Uᴴ * sigmaPlus a b₁ b₂ r p q z * U) * Uᴴ
        = (U * Uᴴ) * sigmaPlus a b₁ b₂ r p q z * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = sigmaPlus a b₁ b₂ r p q z := by
            rw [bellOrderUnitary_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
  rwa [hCancel] at hBack

/-! ## Section 4: Schmidt Reduction & End-to-End Bi-Negativity Proof -/

private def idxOfFin4 : Fin 4 → Idx4
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (1, 1)

private def fin4OfIdx : Idx4 → Fin 4
  | (0, 0) => 0
  | (0, 1) => 1
  | (1, 0) => 2
  | (1, 1) => 3

private lemma idxOfFin4_fin4OfIdx (p : Idx4) : idxOfFin4 (fin4OfIdx p) = p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

private lemma fin4OfIdx_idxOfFin4 (k : Fin 4) : fin4OfIdx (idxOfFin4 k) = k := by
  fin_cases k <;> rfl

private lemma partialTranspose18_kronecker_conj (A B : Mat2) (Y : Op4) :
    partialTranspose18 ((A ⊗ₖ B) * Y * (A ⊗ₖ B)ᴴ) =
      (A ⊗ₖ Bᴴᵀ) * partialTranspose18 Y * (A ⊗ₖ Bᴴᵀ)ᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [partialTranspose18, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    star_mul', star_star]
  ring

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private lemma schmidt_canonical_binegativity {P₀ : Op4} {c s μ : ℝ}
    (hP₀ : P₀.PosSemidef) (hμ : 0 < μ) (hs_nn : 0 ≤ s) (hsc : s ≤ c)
    (hcs_norm : c ^ 2 + s ^ 2 = 1)
    (hker : P₀ *ᵥ (fun p : Idx4 =>
      if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0) = 0)
    (hσ₀ : (partialTranspose18 P₀ - (μ : ℂ) •
      partialTranspose18 (Matrix.vecMulVec
        (fun p : Idx4 => if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0)
        (star (fun p : Idx4 => if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0)))).PosSemidef) :
    (partialTranspose18 P₀ + (μ : ℂ) •
      partialTranspose18 (Matrix.vecMulVec
        (fun p : Idx4 => if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0)
        (star (fun p : Idx4 => if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0)))).PosSemidef := by
  let ψ₀ : Idx4 → ℂ := fun p => if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0
  let Q₀ : Op4 := partialTranspose18 (Matrix.vecMulVec ψ₀ (star ψ₀))
  change (partialTranspose18 P₀ + (μ : ℂ) • Q₀).PosSemidef
  have hc_pos : 0 < c := by nlinarith
  by_cases hs0 : s = 0
  · have hQ₀_psd : Q₀.PosSemidef := by
      have hQ_eq : Q₀ = ((c ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (Pi.single ((0, 0) : Idx4) (1 : ℂ))
            (star (Pi.single ((0, 0) : Idx4) (1 : ℂ))) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          simp [Q₀, ψ₀, hs0, partialTranspose18, Matrix.vecMulVec_apply, sq]
      rw [hQ_eq]
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul
        (Complex.zero_le_real.mpr (sq_nonneg c))
    have hSum : partialTranspose18 P₀ + (μ : ℂ) • Q₀ =
        (partialTranspose18 P₀ - (μ : ℂ) • Q₀) + ((2 * μ : ℝ) : ℂ) • Q₀ := by
      ext p q; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    rw [hSum]
    exact hσ₀.add (hQ₀_psd.smul (Complex.zero_le_real.mpr (by linarith)))
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let B_emb : Matrix Idx4 (Fin 3) ℂ := fun p k =>
      if k = 0 then (if p = (0, 0) then (s : ℂ) else if p = (1, 1) then -(c : ℂ) else 0)
      else if k = 1 then (if p = (0, 1) then 1 else 0)
      else (if p = (1, 0) then 1 else 0)
    have hBB : B_emb * B_embᴴ = (1 : Op4) - Matrix.vecMulVec ψ₀ (star ψ₀) := by
      have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_norm
      have hcs_s : (s : ℂ) * (s : ℂ) = 1 - (c : ℂ) * (c : ℂ) := by linear_combination hcsC
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [B_emb, ψ₀, hcs_s] <;> ring
    have hP_proj_R : P₀ * Matrix.vecMulVec ψ₀ (star ψ₀) = 0 := by
      ext p q
      have hp : (P₀ *ᵥ ψ₀) p = 0 := congrFun hker p
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at hp
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.zero_apply]
      linear_combination star (ψ₀ q) * hp
    have hP_proj_L : Matrix.vecMulVec ψ₀ (star ψ₀) * P₀ = 0 := by
      have := congrArg Matrix.conjTranspose hP_proj_R
      have hQ_herm : (Matrix.vecMulVec ψ₀ (star ψ₀))ᴴ = Matrix.vecMulVec ψ₀ (star ψ₀) := by
        ext p q; simp [Matrix.vecMulVec_apply, mul_comm]
      simpa [Matrix.conjTranspose_mul, hP₀.isHermitian.eq, hQ_herm] using this
    let M₃ : Mat3 := B_embᴴ * P₀ * B_emb
    have hM₃_psd : M₃.PosSemidef := by
      have := hP₀.mul_mul_conjTranspose_same (B_embᴴ)
      simpa [M₃, Matrix.conjTranspose_conjTranspose] using this
    have hP₀_decomp : P₀ = B_emb * M₃ * B_embᴴ := by
      dsimp only [M₃]
      calc P₀ = ((1 : Op4) - Matrix.vecMulVec ψ₀ (star ψ₀)) * P₀ *
              ((1 : Op4) - Matrix.vecMulVec ψ₀ (star ψ₀)) := by
            rw [Matrix.sub_mul, Matrix.one_mul, hP_proj_L, sub_zero,
              Matrix.mul_sub, Matrix.mul_one, hP_proj_R, sub_zero]
        _ = (B_emb * B_embᴴ) * P₀ * (B_emb * B_embᴴ) := by rw [hBB]
        _ = B_emb * (B_embᴴ * P₀ * B_emb) * B_embᴴ := by simp only [Matrix.mul_assoc]
    let smu : ℝ := Real.sqrt μ
    let scs : ℝ := Real.sqrt (c * s)
    have hsmu_pos : 0 < smu := Real.sqrt_pos.mpr hμ
    have hscs_pos : 0 < scs := Real.sqrt_pos.mpr (mul_pos hc_pos hs_pos)
    have hsmu_sq : smu * smu = μ := Real.mul_self_sqrt hμ.le
    have hscs_sq : scs * scs = c * s := Real.mul_self_sqrt (mul_pos hc_pos hs_pos).le
    let D₃ : Mat3 := Matrix.diagonal
      ![((smu⁻¹ : ℝ) : ℂ), (((smu * scs)⁻¹ : ℝ) : ℂ), (((smu * scs)⁻¹ : ℝ) : ℂ)]
    let N_mat : Mat3 := D₃ * M₃ * D₃ᴴ
    have hN_psd : N_mat.PosSemidef := hM₃_psd.mul_mul_conjTranspose_same D₃
    have hN_herm : N_mat.IsHermitian := hN_psd.isHermitian
    let a : ℝ := (N_mat 0 0).re
    let b₁ : ℝ := (N_mat 1 1).re
    let b₂ : ℝ := (N_mat 2 2).re
    let p : ℂ := N_mat 0 1
    let q : ℂ := N_mat 0 2
    let z : ℂ := N_mat 1 2
    have hN_eq : N_mat = tildeN a b₁ b₂ p q z := by
      have ha_im := (Complex.nonneg_iff.mp (hN_psd.diag_nonneg (i := 0))).2
      have hb₁_im := (Complex.nonneg_iff.mp (hN_psd.diag_nonneg (i := 1))).2
      have hb₂_im := (Complex.nonneg_iff.mp (hN_psd.diag_nonneg (i := 2))).2
      have hsym : ∀ i j : Fin 3, N_mat j i = star (N_mat i j) := fun i j => by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hN_herm.eq j) i).symm
      ext i j
      fin_cases i <;> fin_cases j
      · exact Complex.ext rfl ha_im.symm
      · rfl
      · rfl
      · simpa [tildeN, p] using hsym 0 1
      · exact Complex.ext rfl hb₁_im.symm
      · rfl
      · simpa [tildeN, q] using hsym 0 2
      · simpa [tildeN, z] using hsym 1 2
      · exact Complex.ext rfl hb₂_im.symm
    have hTildeN_psd : (tildeN a b₁ b₂ p q z).PosSemidef := hN_eq ▸ hN_psd
    let r : ℝ := (c ^ 2) / (s ^ 2)
    have hr_pos : 0 < r := div_pos (sq_pos_of_pos hc_pos) (sq_pos_of_pos hs_pos)
    let fDiag : Fin 4 → ℝ :=
      ![(smu * s)⁻¹, (smu * scs)⁻¹, (smu * scs)⁻¹, (smu * c)⁻¹]
    let fInvDiag : Fin 4 → ℝ :=
      ![smu * s, smu * scs, smu * scs, smu * c]
    let F : Matrix (Fin 4) Idx4 ℂ := fun i j =>
      if idxOfFin4 i = j then ((fDiag i : ℝ) : ℂ) else 0
    let F_inv : Matrix Idx4 (Fin 4) ℂ := fun i j =>
      if i = idxOfFin4 j then ((fInvDiag j : ℝ) : ℂ) else 0
    have hFF : F_inv * F = 1 := by
      ext p1 p2
      have h1 : ∀ k : Fin 4, fInvDiag k * fDiag k = 1 := by
        intro k
        fin_cases k
        · dsimp [fInvDiag, fDiag]; exact mul_inv_cancel₀ (mul_ne_zero hsmu_pos.ne' hs_pos.ne')
        · dsimp [fInvDiag, fDiag]; exact mul_inv_cancel₀ (mul_ne_zero hsmu_pos.ne' hscs_pos.ne')
        · dsimp [fInvDiag, fDiag]; exact mul_inv_cancel₀ (mul_ne_zero hsmu_pos.ne' hscs_pos.ne')
        · dsimp [fInvDiag, fDiag]; exact mul_inv_cancel₀ (mul_ne_zero hsmu_pos.ne' hc_pos.ne')
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
      rcases p1 with ⟨i1, i2⟩; rcases p2 with ⟨j1, j2⟩
      fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
        simp [F, F_inv, idxOfFin4] <;> norm_cast <;> simpa using h1 _
    let D₃_inv : Mat3 := Matrix.diagonal
      ![(smu : ℂ), ((smu * scs : ℝ) : ℂ), ((smu * scs : ℝ) : ℂ)]
    have hsmuC : (smu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsmu_pos.ne'
    have hscsC : (scs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscs_pos.ne'
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hscs2C : (scs : ℂ) ^ 2 = (c : ℂ) * (s : ℂ) := by
      rw [sq]; exact_mod_cast hscs_sq
    have hDD : D₃_inv * D₃ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D₃_inv, D₃] <;> field_simp [hsmuC, hscsC]
    have hM₃_eq : M₃ = D₃_inv * tildeN a b₁ b₂ p q z * D₃_invᴴ := by
      rw [← hN_eq]
      dsimp only [N_mat]
      have hDD_H : D₃ᴴ * D₃_invᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hDD, Matrix.conjTranspose_one]
      calc M₃ = (D₃_inv * D₃) * M₃ * (D₃ᴴ * D₃_invᴴ) := by
            rw [hDD, hDD_H, Matrix.one_mul, Matrix.mul_one]
        _ = D₃_inv * (D₃ * M₃ * D₃ᴴ) * D₃_invᴴ := by simp only [Matrix.mul_assoc]
    have hM₃_eval : M₃ =
        !![((smu * smu * a : ℝ) : ℂ), ((smu * smu * scs : ℝ) : ℂ) * p, ((smu * smu * scs : ℝ) : ℂ) * q;
           ((smu * smu * scs : ℝ) : ℂ) * star p, ((smu * smu * (scs * scs) * b₁ : ℝ) : ℂ), ((smu * smu * (scs * scs) : ℝ) : ℂ) * z;
           ((smu * smu * scs : ℝ) : ℂ) * star q, ((smu * smu * (scs * scs) : ℝ) : ℂ) * star z, ((smu * smu * (scs * scs) * b₂ : ℝ) : ℂ)] := by
      rw [hM₃_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D₃_inv, tildeN, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hF_conj_apply : ∀ (A : Op4) (i j : Fin 4),
        (F * A * Fᴴ) i j = ((fDiag i : ℝ) : ℂ) * A (idxOfFin4 i) (idxOfFin4 j) * ((fDiag j : ℝ) : ℂ) := by
      intro A i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [F, idxOfFin4]
    have hP₀_entry : ∀ p q : Idx4,
        P₀ p q = ∑ k : Fin 3, ∑ l : Fin 3, B_emb p k * M₃ k l * star (B_emb q l) := by
      intro p q
      rw [hP₀_decomp]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
      ring
    have hF_PT : F * partialTranspose18 P₀ * Fᴴ =
        !![(a : ℂ), star p, q, z;
           p, (b₁ : ℂ), -(a : ℂ), -star p;
           star q, -(a : ℂ), (b₂ : ℂ), -q;
           star z, -p, -star q, (a : ℂ)] := by
      ext i j
      rw [hF_conj_apply]
      dsimp only [partialTranspose18]
      rw [hP₀_entry, hM₃_eval]
      fin_cases i <;> fin_cases j <;>
        simp [fDiag, idxOfFin4, B_emb, Fin.sum_univ_three] <;>
        field_simp [hsmuC, hscsC, hcC, hsC] <;>
        (try rw [hscs2C]) <;> ring
    have hF_Q : F * ((μ : ℂ) • Q₀) * Fᴴ =
        !![(r : ℂ), 0, 0, 0;
           0, 0, 1, 0;
           0, 1, 0, 0;
           0, 0, 0, ((r⁻¹ : ℝ) : ℂ)] := by
      ext i j
      rw [hF_conj_apply, ← hsmu_sq]
      fin_cases i <;> fin_cases j <;>
        simp [fDiag, idxOfFin4, Q₀, ψ₀, r, partialTranspose18, Matrix.vecMulVec_apply,
          Matrix.smul_apply, Pi.star_apply] <;>
        field_simp [hsmuC, hscsC, hcC, hsC] <;>
        (try rw [hscs2C]) <;> ring
    have hSm_eq : F * (partialTranspose18 P₀ - (μ : ℂ) • Q₀) * Fᴴ = sigmaMinus a b₁ b₂ r p q z := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hF_PT, hF_Q]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaMinus] <;> ring
    have hSp_eq : F * (partialTranspose18 P₀ + (μ : ℂ) • Q₀) * Fᴴ = sigmaPlus a b₁ b₂ r p q z := by
      rw [Matrix.mul_add, Matrix.add_mul, hF_PT, hF_Q]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPlus] <;> ring
    have hSm_psd : (sigmaMinus a b₁ b₂ r p q z).PosSemidef := by
      rw [← hSm_eq]
      exact hσ₀.mul_mul_conjTranspose_same F
    have hSp_psd : (sigmaPlus a b₁ b₂ r p q z).PosSemidef :=
      sigmaPlus_posSemidef hr_pos hTildeN_psd hSm_psd
    have hBack := hSp_psd.mul_mul_conjTranspose_same F_inv
    rw [← hSp_eq] at hBack
    have hCancel : F_inv * (F * (partialTranspose18 P₀ + (μ : ℂ) • Q₀) * Fᴴ) * F_invᴴ =
        partialTranspose18 P₀ + (μ : ℂ) • Q₀ := by
      have hFF_H : Fᴴ * F_invᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hFF, Matrix.conjTranspose_one]
      calc F_inv * (F * (partialTranspose18 P₀ + (μ : ℂ) • Q₀) * Fᴴ) * F_invᴴ
          = (F_inv * F) * (partialTranspose18 P₀ + (μ : ℂ) • Q₀) * (Fᴴ * F_invᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = partialTranspose18 P₀ + (μ : ℂ) • Q₀ := by
              rw [hFF, hFF_H, Matrix.one_mul, Matrix.mul_one]
    rwa [hCancel] at hBack

/-- **Main Bi-Negativity Theorem (`OpenQuantumProblem18.qubit_binegativity`):**
For every positive semidefinite two-qubit operator $\sigma$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$,
$\lvert \sigma^{T_2} \rvert^{T_2}$ is positive semidefinite. -/
theorem qubit_binegativity_posSemidef (σ : Op4) (hσ : σ.PosSemidef) :
    (partialTranspose18 (cfc (fun x : ℝ => |x|) (partialTranspose18 σ))).PosSemidef := by
  let X : Op4 := partialTranspose18 σ
  have hX : X.IsHermitian := partialTranspose18_isHermitian hσ.isHermitian
  let U : Op4 := (hX.eigenvectorUnitary : Op4)
  have hU : U ∈ Matrix.unitaryGroup Idx4 ℂ := hX.eigenvectorUnitary.property
  let ev : Idx4 → ℝ := hX.eigenvalues
  have hspec_X : X = U * Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) * star U := by
    simpa [X, U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.spectral_theorem
  have hcfc_X : cfc (fun x : ℝ => |x|) X =
      U * Matrix.diagonal (fun k => ((|ev k| : ℝ) : ℂ)) * star U := by
    rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  by_cases hneg : ∃ i₀ : Idx4, ev i₀ < 0
  · obtain ⟨i₀, hi₀⟩ := hneg
    have hrest_nn : ∀ k : Idx4, k ≠ i₀ → 0 ≤ ev k := by
      intro k hk
      by_contra hlt
      push Not at hlt
      exact hk (at_most_one_neg_eigenvalue hσ hX hlt hi₀)
    let μ : ℝ := -ev i₀
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith
    let ψ : Idx4 → ℂ := fun p => U p i₀
    have hψ_norm : star ψ ⬝ᵥ ψ = 1 := by simpa using unitary_col_dot hU i₀ i₀
    have hrank1_U : Matrix.vecMulVec ψ (star ψ) =
        U * Matrix.diagonal (fun k : Idx4 => if k = i₀ then (1 : ℂ) else 0) * star U := by
      ext p q
      simp [ψ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        Matrix.star_eq_conjTranspose]
    let dP : Idx4 → ℝ := fun k => if k = i₀ then 0 else ev k
    have hdP_nn : ∀ k : Idx4, 0 ≤ dP k := by
      intro k
      dsimp [dP]
      by_cases hk : k = i₀
      · simp [hk]
      · simp [hk, hrest_nn k hk]
    let P : Op4 := U * Matrix.diagonal (fun k => ((dP k : ℝ) : ℂ)) * star U
    have hP_psd : P.PosSemidef := by
      have hD : (Matrix.diagonal (fun k => ((dP k : ℝ) : ℂ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun k => Complex.zero_le_real.mpr (hdP_nn k)
      simpa [P, Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same U
    have hP_ker : P *ᵥ ψ = 0 := by
      dsimp only [P]
      have := unitary_diag_mulVec_col hU (fun k => ((dP k : ℝ) : ℂ)) i₀
      simpa [ψ, dP] using this
    have hX_decomp : X = P - (μ : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
      rw [hspec_X, hrank1_U]
      dsimp only [P, dP, μ]
      have hdiag : Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (((if k = i₀ then 0 else ev k) : ℝ) : ℂ)) -
            ((-ev i₀ : ℝ) : ℂ) • Matrix.diagonal (fun k : Idx4 => if k = i₀ then (1 : ℂ) else 0) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          by_cases ha : a = i₀ <;> simp [ha]
        · simp [hab]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have habs_decomp : cfc (fun x : ℝ => |x|) X = P + (μ : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
      rw [hcfc_X, hrank1_U]
      dsimp only [P, dP, μ]
      have hdiag : Matrix.diagonal (fun k => ((|ev k| : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (((if k = i₀ then 0 else ev k) : ℝ) : ℂ)) +
            ((-ev i₀ : ℝ) : ℂ) • Matrix.diagonal (fun k : Idx4 => if k = i₀ then (1 : ℂ) else 0) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          by_cases ha : a = i₀
          · subst ha; simp [abs_of_neg hi₀]
          · simp [ha, abs_of_nonneg (hrest_nn a ha)]
        · simp [hab]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hσ_eq : σ = partialTranspose18 P - (μ : ℂ) • partialTranspose18 (Matrix.vecMulVec ψ (star ψ)) := by
      calc σ = partialTranspose18 X := rfl
        _ = partialTranspose18 P - (μ : ℂ) • partialTranspose18 (Matrix.vecMulVec ψ (star ψ)) := by
              rw [hX_decomp, partialTranspose18_sub, partialTranspose18_smul]
    let Mψ : Mat2 := fun a b => ψ (a, b)
    obtain ⟨U_L, U_R, c, s, hUL, hUR, hs_nn, hsc, hMψ⟩ := svd_mat2 Mψ
    let V_R : Mat2 := (U_R)ᴴᵀ
    have hVR : V_R ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have h1 : star U_R * U_R = 1 := Matrix.mem_unitaryGroup_iff'.mp hUR
      ext i j
      have hij := congrFun (congrFun h1 j) i
      simpa [V_R, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two,
        Matrix.one_apply, eq_comm, mul_comm] using hij
    let W_loc : Op4 := U_L ⊗ₖ V_R
    let W_pt : Op4 := U_L ⊗ₖ U_R
    have hW_loc : W_loc ∈ Matrix.unitaryGroup Idx4 ℂ := Matrix.kronecker_mem_unitary hUL hVR
    have hW_pt : W_pt ∈ Matrix.unitaryGroup Idx4 ℂ := Matrix.kronecker_mem_unitary hUL hUR
    let ψ₀ : Idx4 → ℂ := fun p => if p = (0, 0) then (c : ℂ) else if p = (1, 1) then (s : ℂ) else 0
    have hW_ψ₀ : W_loc *ᵥ ψ₀ = ψ := by
      ext ⟨a, b⟩
      have hab := congrFun (congrFun hMψ a) b
      simp only [Mψ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hab
      simp only [W_loc, V_R, ψ₀, mulVec, dotProduct, Matrix.kronecker_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hab]
      simp
      ring
    have hcs_norm : c ^ 2 + s ^ 2 = 1 := by
      have hnorm0 : star ψ₀ ⬝ᵥ ψ₀ = star ψ ⬝ᵥ ψ := by
        have hunit : W_locᴴ * W_loc = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_loc
        rw [← hW_ψ₀, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          hunit, Matrix.vecMul_one]
      rw [hψ_norm] at hnorm0
      have heval : (star ψ₀ ⬝ᵥ ψ₀).re = c ^ 2 + s ^ 2 := by
        simp [ψ₀, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sq]
      have h1re : (1 : ℂ).re = 1 := Complex.one_re
      linarith [congrArg Complex.re hnorm0, heval, h1re]
    let P₀ : Op4 := W_locᴴ * P * W_loc
    have hP₀_psd : P₀.PosSemidef := by
      have := hP_psd.mul_mul_conjTranspose_same (W_locᴴ)
      simpa [P₀, Matrix.conjTranspose_conjTranspose] using this
    have hP₀_ker : P₀ *ᵥ ψ₀ = 0 := by
      dsimp only [P₀]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW_ψ₀, hP_ker,
        Matrix.mulVec_zero]
    have hPT_cov : ∀ Y : Op4,
        partialTranspose18 (W_locᴴ * Y * W_loc) = W_ptᴴ * partialTranspose18 Y * W_pt := by
      intro Y
      have hWL : W_locᴴ = U_Lᴴ ⊗ₖ V_Rᴴ := Matrix.conjTranspose_kronecker U_L V_R
      have hWP : W_ptᴴ = U_Lᴴ ⊗ₖ U_Rᴴ := Matrix.conjTranspose_kronecker U_L U_R
      have hVR_ht : (V_Rᴴ)ᴴᵀ = U_Rᴴ := by
        ext i j; simp [V_R]
      calc partialTranspose18 (W_locᴴ * Y * W_loc)
          = partialTranspose18 ((U_Lᴴ ⊗ₖ V_Rᴴ) * Y * (U_Lᴴ ⊗ₖ V_Rᴴ)ᴴ) := by
              rw [← hWL, Matrix.conjTranspose_conjTranspose]
        _ = (U_Lᴴ ⊗ₖ (V_Rᴴ)ᴴᵀ) * partialTranspose18 Y * (U_Lᴴ ⊗ₖ (V_Rᴴ)ᴴᵀ)ᴴ :=
              partialTranspose18_kronecker_conj (U_Lᴴ) (V_Rᴴ) Y
        _ = W_ptᴴ * partialTranspose18 Y * W_pt := by
              rw [hVR_ht, ← hWP, Matrix.conjTranspose_conjTranspose]
    have hrank1_ψ₀ : Matrix.vecMulVec ψ₀ (star ψ₀) = W_locᴴ * Matrix.vecMulVec ψ (star ψ) * W_loc := by
      have hψ₀_eq : ψ₀ = W_locᴴ *ᵥ ψ := by
        have hunit : W_locᴴ * W_loc = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_loc
        rw [← hW_ψ₀, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
      ext p q
      simp only [hψ₀_eq, Matrix.vecMulVec_apply, Pi.star_apply, mulVec, dotProduct,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        star_add, star_mul', star_star]
      ring
    have hσ₀_psd : (partialTranspose18 P₀ - (μ : ℂ) •
        partialTranspose18 (Matrix.vecMulVec ψ₀ (star ψ₀))).PosSemidef := by
      have hrew : partialTranspose18 P₀ - (μ : ℂ) •
          partialTranspose18 (Matrix.vecMulVec ψ₀ (star ψ₀)) = W_ptᴴ * σ * W_pt := by
        dsimp only [P₀]
        rw [hrank1_ψ₀, hPT_cov P, hPT_cov (Matrix.vecMulVec ψ (star ψ)), hσ_eq]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hrew]
      simpa [Matrix.conjTranspose_conjTranspose] using hσ.mul_mul_conjTranspose_same (W_ptᴴ)
    have hB₀_psd := schmidt_canonical_binegativity hP₀_psd hμ_pos hs_nn hsc hcs_norm hP₀_ker hσ₀_psd
    have hB_rew : partialTranspose18 (cfc (fun x : ℝ => |x|) X) =
        W_pt * (partialTranspose18 P₀ + (μ : ℂ) •
          partialTranspose18 (Matrix.vecMulVec ψ₀ (star ψ₀))) * W_ptᴴ := by
      have h1 : partialTranspose18 P₀ + (μ : ℂ) •
          partialTranspose18 (Matrix.vecMulVec ψ₀ (star ψ₀)) =
          W_ptᴴ * partialTranspose18 (cfc (fun x : ℝ => |x|) X) * W_pt := by
        dsimp only [P₀]
        rw [hrank1_ψ₀, hPT_cov P, hPT_cov (Matrix.vecMulVec ψ (star ψ)), habs_decomp,
          partialTranspose18_add, partialTranspose18_smul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1]
      have hWW : W_pt * W_ptᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_pt
      calc partialTranspose18 (cfc (fun x : ℝ => |x|) X)
          = (W_pt * W_ptᴴ) * partialTranspose18 (cfc (fun x : ℝ => |x|) X) * (W_pt * W_ptᴴ) := by
              rw [hWW, Matrix.one_mul, Matrix.mul_one]
        _ = W_pt * (W_ptᴴ * partialTranspose18 (cfc (fun x : ℝ => |x|) X) * W_pt) * W_ptᴴ := by
              simp only [Matrix.mul_assoc]
    rw [hB_rew]
    exact hB₀_psd.mul_mul_conjTranspose_same W_pt
  · push Not at hneg
    have hcfc_id : cfc (fun x : ℝ => |x|) X = X := by
      rw [hcfc_X, hspec_X]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab; simp [abs_of_nonneg (hneg a)]
      · simp [hab]
    rw [hcfc_id]
    exact hσ

end

end OQP18Proofs
