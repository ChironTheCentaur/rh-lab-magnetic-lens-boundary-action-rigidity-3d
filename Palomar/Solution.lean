/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.MagneticLensRigidity3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace MagneticLensBoundaryActionRigidity3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace NNReal

abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)

noncomputable def hypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  ε * Real.log (1 + (q 0) ^ 2 + (q 1) ^ 2)

noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

noncomputable def vfXperp (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (-Real.sin (p 2) * dR 0 u p + Real.cos (p 2) * dR 1 u p -
      (d2 0 μ (xy2 p) * Real.cos (p 2) + d2 1 μ (xy2 p) * Real.sin (p 2)) * dR 2 u p)

noncomputable def magCurv2D (μ lam : R2 → ℝ) (p : R3) : ℝ :=
  gaussCurv2D μ (xy2 p) - vfXperp μ (fun z => lam (xy2 z)) p + (lam (xy2 p)) ^ 2

noncomputable def oneFormEval (μ α₀ α₁ : R2 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) * (α₀ (xy2 p) * Real.cos (p 2) + α₁ (xy2 p) * Real.sin (p 2))

noncomputable def magGeodesicVecField (μ lam : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) + lam (xy2 p))

noncomputable def odeFlowEps (W : R3 → R3) (t : ℝ) (p : R3) : R3 :=
  Classical.epsilon (fun γ : ℝ → R3 => γ 0 = p ∧ ∀ s, HasDerivAt γ (W (γ s)) s) t

def IsBoundedContDiff (n : ℕ) (W : R3 → R3) : Prop :=
  ContDiff ℝ n W ∧ ∀ k ≤ n, ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ k W x‖ ≤ C

def IsMagConvexSquareEps (a : ℝ) (μ lam : R2 → ℝ) : Prop :=
  ∀ (p : R3) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₁ p) 0| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₁ p) 1| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₂ p) 0| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t₂ p) 1| < a →
    |xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 0| < a ∧
      |xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 1| < a

def HasUniformMagEscapeTimeEps (L T : ℝ) (μ lam : R2 → ℝ) : Prop :=
  0 < T ∧ ∀ (p : R3), |p 0| ≤ L → |p 1| ≤ L → ∀ (t : ℝ), T ≤ |t| →
    ¬ (|xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 0| < L / 2 ∧
      |xy2 (odeFlowEps (magGeodesicVecField μ lam) t p) 1| < L / 2)

noncomputable def magCurveAction2D (μ α₀ α₁ : R2 → ℝ) (γ : ℝ → R2) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    (Real.exp (μ (γ t)) * ‖deriv γ t‖ +
      α₀ (γ t) * deriv (fun τ => γ τ 0) t + α₁ (γ t) * deriv (fun τ => γ τ 1) t)

noncomputable def posMagPot1 (A ω : ℝ) (q : R2) : ℝ :=
  A * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2

noncomputable def posMagField (ε A ω : ℝ) (q : R2) : ℝ :=
  Real.exp (-2 * hypConfFactor ε q) *
    (A * ω * Real.sin (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 +
      4 * A * q 0 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3)

section Bridge

private lemma magFlowEps_eq {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (t : ℝ) (p : R3) :
    odeFlowEps (magGeodesicVecField μ lam) t p =
      MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hK t p := by
  have hex : ∃ γ : ℝ → R3, γ 0 = p ∧ ∀ s, HasDerivAt γ (magGeodesicVecField μ lam (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hK s p,
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_zero hM hK p,
      fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_hasDerivAt hM hK p s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique hM hK hspec.1 hspec.2 t

private lemma toExtMagConvex {a : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : IsMagConvexSquareEps a μ lam) :
    MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.IsMagConvexSquare a hM hK := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hres := h p t₁ t₂ t ht1 ht2
    (by rwa [magFlowEps_eq hM hK t₁ p]) (by rwa [magFlowEps_eq hM hK t₁ p])
    (by rwa [magFlowEps_eq hM hK t₂ p]) (by rwa [magFlowEps_eq hM hK t₂ p])
  exact ⟨by rw [← magFlowEps_eq hM hK t p]; exact hres.1,
    by rw [← magFlowEps_eq hM hK t p]; exact hres.2⟩

private lemma fromExtMagConvex {a : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.IsMagConvexSquare a hM hK) :
    IsMagConvexSquareEps a μ lam := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hres := h p t₁ t₂ t ht1 ht2
    (by rwa [← magFlowEps_eq hM hK t₁ p]) (by rwa [← magFlowEps_eq hM hK t₁ p])
    (by rwa [← magFlowEps_eq hM hK t₂ p]) (by rwa [← magFlowEps_eq hM hK t₂ p])
  exact ⟨by rw [magFlowEps_eq hM hK t p]; exact hres.1,
    by rw [magFlowEps_eq hM hK t p]; exact hres.2⟩

private lemma toExtMagEscape {L T : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : HasUniformMagEscapeTimeEps L T μ lam) :
    MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.HasUniformMagEscapeTime L T hM hK := by
  refine ⟨h.1, fun p hp0 hp1 t ht => ?_⟩
  have hres := h.2 p hp0 hp1 t ht
  rwa [magFlowEps_eq hM hK t p] at hres

private lemma fromExtMagEscape {L T : ℝ} {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam))
    (h : MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.HasUniformMagEscapeTime L T hM hK) :
    HasUniformMagEscapeTimeEps L T μ lam := by
  refine ⟨h.1, fun p hp0 hp1 t ht => ?_⟩
  have hres := h.2 p hp0 hp1 t ht
  rwa [← magFlowEps_eq hM hK t p] at hres

end Bridge

theorem magnetic_xray_injective_positive_curv_2d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1) {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    (hW : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquareEps (L / 2) μ lam) (hesc : HasUniformMagEscapeTimeEps L T μ lam)
    {f α₀ α₁ : R2 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ α₀ q = 0 ∧ α₁ q = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, (f (xy2 (odeFlowEps (magGeodesicVecField μ lam) t p)) +
        oneFormEval μ α₀ α₁ (odeFlowEps (magGeodesicVecField μ lam) t p)) = 0) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ y, ψ (mk2 (L / 2) y) = 0 ∧ ψ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, ψ (mk2 x (L / 2)) = 0 ∧ ψ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ α₀ (mk2 x y) = d2 0 ψ (mk2 x y) ∧ α₁ (mk2 x y) = d2 1 ψ (mk2 x y) := by
  have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
      (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam) :=
    ⟨hW.1, hW.2⟩
  obtain ⟨M, K, hM, hKLip⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
  exact MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magnetic_xray_injective_positive_curv_2D
    hL hκ hsmall hμ hlam hK hM hKLip hW' (toExtMagConvex hM hKLip hconv) (toExtMagEscape hM hKLip hesc)
    hf hα₀ hα₁ hsupp fun p hp0 hp1 => by
      have heq : (fun t => f (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) +
          MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.oneFormEval μ α₀ α₁
            (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) =
          (fun t => f (xy2 (odeFlowEps (magGeodesicVecField μ lam) t p)) +
            oneFormEval μ α₀ α₁ (odeFlowEps (magGeodesicVecField μ lam) t p)) := by
        funext t; rw [magFlowEps_eq hM hKLip t p]; rfl
      exact (congrArg (fun F : ℝ → ℝ => ∫ t in (-T)..T, F t) heq).trans (hxray p hp0 hp1)

theorem mag_boundary_action_deformation_rigidity_positive_curv_2d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {μ_s α₀_s α₁_s : ℝ × R2 → ℝ} (hμ_s : ContDiff ℝ 1 μ_s) (hα₀_s : ContDiff ℝ 1 α₀_s) (hα₁_s : ContDiff ℝ 1 α₁_s)
    {μ α₀ α₁ lam f β₀ β₁ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hf : ContDiff ℝ 3 f) (hβ₀ : ContDiff ℝ 3 β₀) (hβ₁ : ContDiff ℝ 3 β₁)
    (hμ0 : ∀ q, μ_s (0, q) = μ q) (hα₀0 : ∀ q, α₀_s (0, q) = α₀ q) (hα₁0 : ∀ q, α₁_s (0, q) = α₁ q)
    (hfs : ∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f q)
    (hβ₀s : ∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₀ q)
    (hβ₁s : ∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₁ q)
    (hlam_eq : ∀ q : R2, lam q = Real.exp (-2 * μ q) * (d2 1 α₀ q - d2 0 α₁ q))
    (hK : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    (hW : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquareEps (L / 2) μ lam) (hesc : HasUniformMagEscapeTimeEps L T μ lam)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ β₀ q = 0 ∧ β₁ q = 0)
    (hstat : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
        (∀ t, γ_s (0, t) = xy2 (odeFlowEps (magGeodesicVecField μ lam) t p)) ∧
        (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
        deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
          (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ y, ψ (mk2 (L / 2) y) = 0 ∧ ψ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, ψ (mk2 x (L / 2)) = 0 ∧ ψ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ β₀ (mk2 x y) = d2 0 ψ (mk2 x y) ∧ β₁ (mk2 x y) = d2 1 ψ (mk2 x y) := by
  have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
      (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField μ lam) :=
    ⟨hW.1, hW.2⟩
  obtain ⟨M, K, hM, hKLip⟩ :=
    MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
  exact MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magBoundaryAction_deformation_rigidity_positive_curv_2D
    hL hκ hsmall hμ_s hα₀_s hα₁_s hμ hlam hf hβ₀ hβ₁ hμ0 hα₀0 hα₁0 hfs hβ₀s hβ₁s hlam_eq hK
    hM hKLip hW' (toExtMagConvex hM hKLip hconv) (toExtMagEscape hM hKLip hesc) hsupp fun p hp0 hp1 => by
      obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
      exact ⟨γ_s, hγs, fun t => (hγ0 t).trans (congrArg xy2 (magFlowEps_eq hM hKLip t p)), hfixL, hfixR, hd0⟩

theorem magnetic_xray_injective_positive_curv_3d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {f α₀ α₁ α₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 3 α₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) → f p = 0 ∧ α₀ p = 0 ∧ α₁ p = 0 ∧ α₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      IsBoundedContDiff 3 (magGeodesicVecField (μZ z) (lamZ z)) ∧
      IsMagConvexSquareEps (L / 2) (μZ z) (lamZ z) ∧ HasUniformMagEscapeTimeEps L T (μZ z) (lamZ z) ∧
      ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
        ∫ t in (-T)..T, (f (mk3 (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z))
            (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p)) = 0)
    {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      IsBoundedContDiff 3 (magGeodesicVecField (μX x) (lamX x)) ∧
      IsMagConvexSquareEps (L / 2) (μX x) (lamX x) ∧ HasUniformMagEscapeTimeEps L T (μX x) (lamX x) ∧
      ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
        ∫ t in (-T)..T, (f (mk3 x (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1)))
            (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p)) = 0) :
    ∃ ψ : R3 → ℝ,
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧ HasDerivAt (fun s => ψ (mk3 s y z)) (α₀ (mk3 x y z)) x ∧
        HasDerivAt (fun s => ψ (mk3 x s z)) (α₁ (mk3 x y z)) y ∧
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (α₂ (mk3 x y z)) (Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  refine MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magnetic_xray_injective_positive_curv_3D
    (T := T) hL hκ hsmall hf hα₀ hα₁ hα₂ hsupp (μZ := μZ) (lamZ := lamZ) ?_ (μX := μX) (lamX := lamX) ?_
  · intro z hz
    obtain ⟨hμ, hlam, hK, hW, hconv, hesc, hxray⟩ := hZ z hz
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μZ z) (lamZ z)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, M, K, hM, hKLip, hW', toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc,
      fun p hp0 hp1 => ?_⟩
    have heq : (fun t => f (mk3 (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 0)
          (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 1) z) +
          MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.oneFormEval (μZ z)
            (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z))
            (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) =
        (fun t => f (mk3 (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p) 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z)) (fun q => α₁ (mk3 (q 0) (q 1) z))
            (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p)) := by
      funext t; rw [magFlowEps_eq hM hKLip t p]; rfl
    exact (congrArg (fun F : ℝ → ℝ => ∫ t in (-T)..T, F t) heq).trans (hxray p hp0 hp1)
  · intro x hx
    obtain ⟨hμ, hlam, hK, hW, hconv, hesc, hxray⟩ := hX x hx
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μX x) (lamX x)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, M, K, hM, hKLip, hW', toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc,
      fun p hp0 hp1 => ?_⟩
    have heq : (fun t => f (mk3 x (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 0)
          (xy2 (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p) 1)) +
          MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.oneFormEval (μX x)
            (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1)))
            (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicFlow2D hM hKLip t p)) =
        (fun t => f (mk3 x (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 0)
          (xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p) 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1))) (fun q => α₂ (mk3 x (q 0) (q 1)))
            (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p)) := by
      funext t; rw [magFlowEps_eq hM hKLip t p]; rfl
    exact (congrArg (fun F : ℝ → ℝ => ∫ t in (-T)..T, F t) heq).trans (hxray p hp0 hp1)

theorem mag_boundary_action_deformation_rigidity_positive_curv_3d {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {f β₀ β₁ β₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hβ₀ : ContDiff ℝ 3 β₀) (hβ₁ : ContDiff ℝ 3 β₁) (hβ₂ : ContDiff ℝ 3 β₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) → f p = 0 ∧ β₀ p = 0 ∧ β₁ p = 0 ∧ β₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      ∃ (μ_s α₀_s α₁_s : ℝ × R2 → ℝ) (α₀ α₁ : R2 → ℝ),
        ContDiff ℝ 1 μ_s ∧ ContDiff ℝ 1 α₀_s ∧ ContDiff ℝ 1 α₁_s ∧
        (∀ q, μ_s (0, q) = μZ z q) ∧ (∀ q, α₀_s (0, q) = α₀ q) ∧ (∀ q, α₁_s (0, q) = α₁ q) ∧
        (∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f (mk3 (q 0) (q 1) z)) ∧
        (∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₀ (mk3 (q 0) (q 1) z)) ∧
        (∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₁ (mk3 (q 0) (q 1) z)) ∧
        (∀ q, lamZ z q = Real.exp (-2 * μZ z q) * (d2 1 α₀ q - d2 0 α₁ q)) ∧
        IsBoundedContDiff 3 (magGeodesicVecField (μZ z) (lamZ z)) ∧
        IsMagConvexSquareEps (L / 2) (μZ z) (lamZ z) ∧ HasUniformMagEscapeTimeEps L T (μZ z) (lamZ z) ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
            (∀ t, γ_s (0, t) = xy2 (odeFlowEps (magGeodesicVecField (μZ z) (lamZ z)) t p)) ∧
            (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
            deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
              (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0)
    {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        ∀ θ ∈ Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      ∃ (μ_s α₀_s α₁_s : ℝ × R2 → ℝ) (α₀ α₁ : R2 → ℝ),
        ContDiff ℝ 1 μ_s ∧ ContDiff ℝ 1 α₀_s ∧ ContDiff ℝ 1 α₁_s ∧
        (∀ q, μ_s (0, q) = μX x q) ∧ (∀ q, α₀_s (0, q) = α₀ q) ∧ (∀ q, α₁_s (0, q) = α₁ q) ∧
        (∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f (mk3 x (q 0) (q 1))) ∧
        (∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₁ (mk3 x (q 0) (q 1))) ∧
        (∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₂ (mk3 x (q 0) (q 1))) ∧
        (∀ q, lamX x q = Real.exp (-2 * μX x q) * (d2 1 α₀ q - d2 0 α₁ q)) ∧
        IsBoundedContDiff 3 (magGeodesicVecField (μX x) (lamX x)) ∧
        IsMagConvexSquareEps (L / 2) (μX x) (lamX x) ∧ HasUniformMagEscapeTimeEps L T (μX x) (lamX x) ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
            (∀ t, γ_s (0, t) = xy2 (odeFlowEps (magGeodesicVecField (μX x) (lamX x)) t p)) ∧
            (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
            deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
              (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0) :
    ∃ ψ : R3 → ℝ,
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ∀ z ∈ Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧ HasDerivAt (fun s => ψ (mk3 s y z)) (β₀ (mk3 x y z)) x ∧
        HasDerivAt (fun s => ψ (mk3 x s z)) (β₁ (mk3 x y z)) y ∧
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (β₂ (mk3 x y z)) (Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Icc (-L / 2) (L / 2), ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  refine MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.magBoundaryAction_deformation_rigidity_positive_curv_3D
    (T := T) hL hκ hsmall hf hβ₀ hβ₁ hβ₂ hsupp (μZ := μZ) (lamZ := lamZ) ?_ (μX := μX) (lamX := lamX) ?_
  · intro z hz
    obtain ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, hμs, hα0s, hα1s, hμ0, hα00, hα10,
      hfs, hβ0s, hβ1s, hlam_eq, hW, hconv, hesc, hstat⟩ := hZ z hz
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μZ z) (lamZ z)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, M, K, hM, hKLip,
      hμs, hα0s, hα1s, hμ0, hα00, hα10, hfs, hβ0s, hβ1s, hlam_eq, hW',
      toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc, fun p hp0 hp1 => ?_⟩
    obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
    exact ⟨γ_s, hγs, fun t => (hγ0 t).trans (congrArg xy2 (magFlowEps_eq hM hKLip t p)), hfixL, hfixR, hd0⟩
  · intro x hx
    obtain ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, hμs, hα0s, hα1s, hμ0, hα00, hα10,
      hfs, hβ1s, hβ2s, hlam_eq, hW, hconv, hesc, hstat⟩ := hX x hx
    have hW' : MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.IsBoundedContDiff 3
        (MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D.magGeodesicVecField (μX x) (lamX x)) :=
      ⟨hW.1, hW.2⟩
    obtain ⟨M, K, hM, hKLip⟩ :=
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.isBoundedContDiff_bounds (by norm_num : 1 ≤ 3) hW'
    refine ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, M, K, hM, hKLip,
      hμs, hα0s, hα1s, hμ0, hα00, hα10, hfs, hβ1s, hβ2s, hlam_eq, hW',
      toExtMagConvex hM hKLip hconv, toExtMagEscape hM hKLip hesc, fun p hp0 hp1 => ?_⟩
    obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
    exact ⟨γ_s, hγs, fun t => (hγ0 t).trans (congrArg xy2 (magFlowEps_eq hM hKLip t p)), hfixL, hfixR, hd0⟩

theorem concrete_positive_magnetic_curvature_witness :
    let ε : ℝ := 1 / 500
    let A : ℝ := 1 / 10000
    let ω : ℝ := 10
    let μ : R2 → ℝ := hypConfFactor ε
    let lam : R2 → ℝ := posMagField ε A ω
    let T : ℝ := Real.sqrt (32 * (1 : ℝ) ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * (1 : ℝ) ^ 2))) + 1
    (0 < magCurv2D μ lam (mk3 0 0 (Real.pi / 2))) ∧
    (lam (mk2 (Real.pi / 20) 0) ≠ 0) ∧
    (∀ q : R2, lam q = Real.exp (-2 * μ q) * (d2 1 (fun _ : R2 => (0 : ℝ)) q - d2 0 (posMagPot1 A ω) q)) ∧
    ((9 / 500 : ℝ) * T ^ 2 < 1) ∧
    (∀ p : R3, magCurv2D μ lam p ≤ 9 / 500) ∧
    IsBoundedContDiff 3 (magGeodesicVecField μ lam) ∧
    IsMagConvexSquareEps ((1 : ℝ) / 2) μ lam ∧
    HasUniformMagEscapeTimeEps 1 T μ lam := by
  have hw := MathlibExt.Analysis.Scattering.MagneticLensRigidity3D.concrete_positive_mag_curv_witness
  obtain ⟨M, K, hM, hKLip, hW, hconv, hesc⟩ := hw.2.2.2.2.2
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, ⟨hW.1, hW.2⟩,
    fromExtMagConvex hM hKLip hconv, fromExtMagEscape hM hKLip hesc⟩

end MagneticLensBoundaryActionRigidity3DChallenge
end
