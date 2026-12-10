import Mathlib

open scoped Kronecker ComplexOrder
open Matrix

abbrev SpatiotemporalBorn.MatrixMap (A B R : Type*) [Semiring R] :=
  Matrix A A R →ₗ[R] Matrix B B R

/-- Tensor product of matrix maps in the product basis, following Physlib's
`MatrixMap.kron` (Apache-2.0) as adapted in TrureTuring's `FiniteKrausChannel`. -/
noncomputable def SpatiotemporalBorn.kron
    {A B C D R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    [Fintype D] [DecidableEq C] [CommSemiring R]
    (M₁ : SpatiotemporalBorn.MatrixMap A B R)
    (M₂ : SpatiotemporalBorn.MatrixMap C D R) :
    SpatiotemporalBorn.MatrixMap (A × C) (B × D) R :=
  let matrix := LinearMap.toMatrix
    (Module.Basis.tensorProduct (Matrix.stdBasis R A A) (Matrix.stdBasis R C C))
    (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D))
    (TensorProduct.map M₁ M₂)
  let rows := Equiv.prodProdProdComm B B D D
  let cols := Equiv.prodProdProdComm A A C C
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C)) (Matrix.stdBasis R (B × D) (B × D))
    (Matrix.reindex rows cols matrix)

def SpatiotemporalBorn.IsPositive
    {A B R : Type*} [Fintype A] [Fintype B] [RCLike R]
    (M : SpatiotemporalBorn.MatrixMap A B R) : Prop :=
  ∀ ⦃x⦄, x.PosSemidef → (M x).PosSemidef

def SpatiotemporalBorn.IsCompletelyPositive
    {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [RCLike R]
    (M : SpatiotemporalBorn.MatrixMap A B R) : Prop :=
  ∀ n : ℕ, SpatiotemporalBorn.IsPositive
    (SpatiotemporalBorn.kron M (LinearMap.id : SpatiotemporalBorn.MatrixMap (Fin n) (Fin n) R))

def SpatiotemporalBorn.IsCPTP {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (ε : SpatiotemporalBorn.MatrixMap A B ℂ) : Prop :=
  SpatiotemporalBorn.IsCompletelyPositive ε ∧ ∀ x, (ε x).trace = x.trace

def SpatiotemporalBorn.IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def SpatiotemporalBorn.BornRuleExists {d e : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (ε : SpatiotemporalBorn.MatrixMap (Fin d) (Fin e) ℂ) : Prop :=
  ∃ w : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ,
    ∀ p q, IsStarProjection p → IsStarProjection q →
      (w * (p ⊗ₖ q)).trace = (ε (p * ρ * p) * q).trace

def SpatiotemporalBorn.DiscardPrepare {d e : ℕ}
    (ε : SpatiotemporalBorn.MatrixMap (Fin d) (Fin e) ℂ) : Prop :=
  ∃ σ : Matrix (Fin e) (Fin e) ℂ,
    SpatiotemporalBorn.IsDensity σ ∧ ∀ x, ε x = x.trace • σ

def wishpool_target_prop : Prop :=
  ∀ (d e : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (ε : SpatiotemporalBorn.MatrixMap (Fin d) (Fin e) ℂ),
    SpatiotemporalBorn.IsDensity ρ → SpatiotemporalBorn.IsCPTP ε → 1 ≤ d → 1 ≤ e →
    (SpatiotemporalBorn.BornRuleExists ρ ε ↔
      ρ = (1 / (d : ℂ)) • 1 ∨ SpatiotemporalBorn.DiscardPrepare ε)
