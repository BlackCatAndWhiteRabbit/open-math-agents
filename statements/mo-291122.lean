import Mathlib

/-!
# Subgroups of $\mathbb{Z}^{n}$ with rotational symmetries

Source: https://mathoverflow.net/questions/291122
Credit: @BlackCatAndWhiteRabbit

This is the proposed upper bound with exponent `n - 1` in the first remark.
-/

namespace OMA.S_mo_291122

open Filter
open scoped BigOperators

/-- The Gram matrix for the standard Euclidean inner product on the ambient coordinates. -/
noncomputable def gram {n m : ℕ} {L : Submodule ℤ (Fin n → ℤ)}
    (b : Module.Basis (Fin m) ℤ L) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => ∑ k : Fin n, (b i : Fin n → ℤ) k * (b j : Fin n → ℤ) k

/-- Rank-`m` subgroups of `ℤ^n` of covolume at most `X` with a rotation other than
`±1` on their real span. A lattice-preserving rotation in a lattice basis has an integral
matrix of determinant one that preserves the Gram matrix. -/
def rotationalLattices (n m : ℕ) (X : ℝ) : Set (Submodule ℤ (Fin n → ℤ)) :=
  {L | ∃ b : Module.Basis (Fin m) ℤ L,
    Real.sqrt ((gram b).det : ℝ) ≤ X ∧
    ∃ A : Matrix (Fin m) (Fin m) ℤ,
      A.det = 1 ∧ A ≠ 1 ∧ A ≠ -1 ∧ A.transpose * gram b * A = gram b}

/-- For fixed ambient dimension and rank, the number of such subgroups is
`O(X ^ (n - 1))` as `X` tends to infinity. The count includes nonprimitive subgroups. -/
theorem main : ∀ n m : ℕ, 0 < m → m ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (rotationalLattices n m X).Finite ∧
      ((rotationalLattices n m X).ncard : ℝ) ≤ C * X ^ (n - 1) := by
  sorry

end OMA.S_mo_291122

