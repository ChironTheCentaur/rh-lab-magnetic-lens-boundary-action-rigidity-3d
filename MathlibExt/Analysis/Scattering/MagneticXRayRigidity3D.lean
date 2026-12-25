/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricLiouville3D
public import MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# 3D Magnetic Geodesic Flow, Gauge Invariance, Magnetic Pestov Identity & X-Ray Rigidity

This module establishes Rung 1 of the 3D magnetic geodesic X-ray transform and magnetic boundary
rigidity program (`MAG3D`), working in arbitrary dimension `d` (`d = 3` primary) and on curved
2D/3D isothermal geometries without any strictly convex foliation:

1. **Hamiltonian Magnetic Geodesic Flow & Lorentz 2-Form (`Section 1`):**
   - `magHam G A q := ½ ⟪q.2 - A q.1, G q.1 (q.2 - A q.1)⟫`, `lorentzForm A x u v` (`dA(u, v)`),
     `lorentzCovec A x v` (skew-adjoint Lorentz force operator with `⟪lorentzCovec A x v, v⟫ = 0`).
   - `lorentzForm_gradient_eq_zero`: exact curl-free identity `d(∇ψ) = 0` for `C²` potentials.
   - `isCoerciveOn_magHam`, `magFlow`: global smooth cutoff magnetic Hamiltonian flow reusing
     `MetricGeodesicFlow3D.hamFlow`, with exact energy conservation `magFlow_ham`, Liouville
     volume preservation `magFlow_det_one` / `volume_image_magFlow`, exact curved Lorentz ODE
     `magFlow_kineticMomentum_hasDerivAt`, and time-reversal anti-symmetry `magFlow_velFlip_neg`
     under `A ↦ -A`.

2. **Exact Magnetic Gauge Invariance `(G, A) ~ (G, A + ∇ψ)` & Boundary Action (`Section 2`):**
   - `magGaugeShift ψ (x, ξ) := (x, ξ + ∇ψ(x))`, `magHam_add_gradient`, `lorentzForm_add_gradient`,
     and exact global flow conjugacy `magFlow_add_gradient` (yielding identical spatial curves).
   - `magCurveAction`, `magBoundaryAction` (Mañé action at energy `½`), `pullbackVecField`,
     `magCurveAction_add_gradient`, `magBoundaryAction_add_gradient`, and full
     `Diff₀(Ω) ⋉ C¹₀(Ω)` gauge invariance `magBoundaryAction_pullback_gauge_invariance`.

3. **Exact Curved 2D Magnetic Pestov Identity, `(f, α)` Stability & 3D Slicewise Potential
   Recovery (`Section 3`):**
   - `magVfX μ lam`, `magCurv2D μ lam := K - X_⊥ λ + λ²`, exact commutators `mag_comm_VX`,
     `mag_comm_VXperp`, `mag_comm_XXperp`, skew-adjointness `smInner_magVfX_skew`.
   - `magnetic_pestov_identity_2D`: exact Dairbekov–Paternain–Stefanov–Uhlmann (2007) curved
     magnetic Pestov identity `‖X_λ V u‖_μ² + ‖X_λ u‖_μ² - ⟪K_mag V u, V u⟫_μ = ‖V X_λ u‖_μ²`
     with ZERO curvature or smallness restriction.
   - `magnetic_xray_exact_energy_identity_2D`: exact algebraic cancellation of the 1-form `α` and
     cross terms for `X_λ u = -(f + α_♯) + r`, yielding
     `‖X_λ V u‖_μ² + ‖f - r‖_μ² - ⟪K_mag V u, V u⟫_μ = ‖V r‖_μ²`.
   - `magnetic_xray_stability_nonpos_2D`, `magnetic_xray_solenoidal_injective_nonpos_2D`
     (`K_mag ≤ 0`), `magnetic_xray_stability_small_curv_2D`,
     `magnetic_xray_solenoidal_injective_small_curv_2D` (`K_mag ≤ κ` with `κ C_P < 1`, covering
     flat space with `λ ≠ 0`), and `magnetic_xray_stability_and_solenoidal_injective_3D` (explicit
     3D `L²` stability and global 3D potential `ψ|_{∂Q_L³} = 0` recovery on `[-L/2, L/2]³`).

4. **Concrete Non-Trivial Magnetic Witnesses (`dA ≠ 0`, `Section 4`):**
   - `flatCyclotronA`, `lorentzForm_flatCyclotronA`, `magFlow_flatCyclotronA`: closed-form 3D
     circular cyclotron orbit in a uniform magnetic field `B = b e₂` (`dA ≠ 0`) with explicit
     bending and symmetric-to-Landau gauge conjugacy.
   - `negMagCurv_witness_2D`: concrete curved 2D geometry (`μ(x, y) = x² + y²`, `lam = 1/2`)
     satisfying `K_mag < 0` everywhere on `[-1/2, 1/2]²`.
-/

set_option autoImplicit false

@[expose] public section

open Real Metric Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace NNReal ENNReal BigOperators Matrix
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

namespace MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D

/-! ## Section 1: Hamiltonian Magnetic Geodesic Flow & Lorentz 2-Form `Ω = dA` -/

section MagneticFlow

variable {d : ℕ}

/-- Magnetic Hamiltonian `H_{G, A}(x, ξ) = ½ ⟪ξ - A(x), G(x)(ξ - A(x))⟫` on `T*ℝ^d`. -/
noncomputable def magHam (G : Ed d → Ed d →L[ℝ] Ed d) (A : Ed d → Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2 - A q.1, G q.1 (q.2 - A q.1)⟫

lemma magHam_eq_metricHam (G : Ed d → Ed d →L[ℝ] Ed d) (A : Ed d → Ed d) (q : Phase d) :
    magHam G A q = metricHam G (q.1, q.2 - A q.1) := rfl

/-- Magnetic 2-form `Ω_x(u, v) = dA_x(u, v) = ⟪DA(x) u, v⟫ - ⟪DA(x) v, u⟫`. -/
noncomputable def lorentzForm (A : Ed d → Ed d) (x u v : Ed d) : ℝ :=
  ⟪fderiv ℝ A x u, v⟫ - ⟪fderiv ℝ A x v, u⟫

lemma lorentzForm_antisymm (A : Ed d → Ed d) (x u v : Ed d) :
    lorentzForm A x u v = -lorentzForm A x v u := by
  unfold lorentzForm; ring

lemma lorentzForm_self (A : Ed d → Ed d) (x u : Ed d) : lorentzForm A x u u = 0 := by
  unfold lorentzForm; ring

/-- Helper: `⟪fderiv (gradient ψ) x a, b⟫ = fderiv (fderiv ψ) x a b` for `C²` `ψ`. -/
lemma inner_fderiv_gradient {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 2 ψ) (x a b : Ed d) :
    ⟪fderiv ℝ (gradient ψ) x a, b⟫ = fderiv ℝ (fderiv ℝ ψ) x a b := by
  have hdiff_grad : DifferentiableAt ℝ (gradient ψ) x :=
    (contDiff_gradient (n := 1) hψ).differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => ⟪gradient ψ y, b⟫)
      ((innerSL ℝ b).comp (fderiv ℝ (gradient ψ) x)) x := by
    have hcomm : (fun y => ⟪gradient ψ y, b⟫) = fun y => (innerSL ℝ b) (gradient ψ y) := by
      funext y; simp
    rw [hcomm]
    exact (innerSL ℝ b).hasFDerivAt.comp x hdiff_grad.hasFDerivAt
  have h2 : (fun y => ⟪gradient ψ y, b⟫) = fun y => fderiv ℝ ψ y b := by
    funext y; exact inner_gradient ψ y b
  rw [h2] at h1
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable (by simp) x
  have h3 : HasFDerivAt (fun y => fderiv ℝ ψ y b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
  have heq := congrArg (fun L : Ed d →L[ℝ] ℝ => L a) (h1.unique h3)
  simpa [innerSL_apply_apply, real_inner_comm] using heq

/-- Symmetry of the Hessian of a `C²` function: `fderiv (gradient ψ) x` is self-adjoint. -/
lemma fderiv_gradient_selfAdjoint {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 2 ψ) (x u v : Ed d) :
    ⟪fderiv ℝ (gradient ψ) x u, v⟫ = ⟪u, fderiv ℝ (gradient ψ) x v⟫ := by
  rw [inner_fderiv_gradient hψ x u v, real_inner_comm, inner_fderiv_gradient hψ x v u]
  exact (hψ.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) u v

/-- Exactness (`d² = 0`): the magnetic 2-form of a `C²` gradient `A = ∇ψ` vanishes identically. -/
theorem lorentzForm_gradient_eq_zero {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 2 ψ) (x u v : Ed d) :
    lorentzForm (gradient ψ) x u v = 0 := by
  unfold lorentzForm
  rw [fderiv_gradient_selfAdjoint hψ x u v, real_inner_comm, sub_self]

/-- Skew-adjoint Lorentz force covector operator `Y_x(v) := (DA(x))* v - DA(x) v`. -/
noncomputable def lorentzCovec (A : Ed d → Ed d) (x v : Ed d) : Ed d :=
  (ContinuousLinearMap.adjoint (fderiv ℝ A x)) v - fderiv ℝ A x v

lemma inner_lorentzCovec (A : Ed d → Ed d) (x v w : Ed d) :
    ⟪lorentzCovec A x v, w⟫ = lorentzForm A x w v := by
  unfold lorentzCovec lorentzForm
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm v (fderiv ℝ A x w)]

/-- The Lorentz force does zero mechanical work: `⟪Y_x(v), v⟫ = 0`. -/
lemma inner_lorentzCovec_self (A : Ed d → Ed d) (x v : Ed d) :
    ⟪lorentzCovec A x v, v⟫ = 0 := by
  rw [inner_lorentzCovec, lorentzForm_self]

lemma contDiff_magHam {G : Ed d → Ed d →L[ℝ] Ed d} {A : Ed d → Ed d}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (magHam G A) := by
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => (q.1, q.2 - A q.1)) :=
    contDiff_fst.prodMk (contDiff_snd.sub (hA.comp contDiff_fst))
  exact (contDiff_metricHam hG).comp hshift

lemma isCoerciveOn_magHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (R : ℝ) :
    IsCoerciveOn (magHam G A) R := by
  obtain ⟨C₀, hC₀⟩ := isCoerciveOn_metricHam hG R
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Ed d) (R + 1)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  refine ⟨C₀ + M, fun q hq1 hqH => ?_⟩
  have hq1' : q.1 ∈ closedBall (0 : Ed d) (R + 1) := by
    simpa [mem_closedBall, dist_zero_right] using hq1
  have hp : ‖q.2 - A q.1‖ ≤ C₀ := hC₀ (q.1, q.2 - A q.1) hq1 hqH
  have hAq : ‖A q.1‖ ≤ M := hM q.1 hq1'
  have htri : ‖q.2‖ ≤ ‖q.2 - A q.1‖ + ‖A q.1‖ := by
    simpa [sub_add_cancel] using norm_add_le (q.2 - A q.1) (A q.1)
  linarith

/-- Global smooth cutoff magnetic Hamiltonian flow for `(G, A)` on `closedBall 0 R`. -/
noncomputable def magFlow {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    (t : ℝ) (q : Phase d) : Phase d :=
  hamFlow (contDiff_magHam hG.smooth hA) hR (isCoerciveOn_magHam hG hA R) t q

lemma magFlow_zero {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R) (q : Phase d) :
    magFlow hG hA hR 0 q = q :=
  hamFlow_zero _ _ _ q

lemma magFlow_add {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    (s t : ℝ) (q : Phase d) :
    magFlow hG hA hR (s + t) q = magFlow hG hA hR s (magFlow hG hA hR t q) :=
  hamFlow_add _ _ _ s t q

lemma magFlow_contDiff {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ContDiff ℝ n (fun p : Phase d × ℝ => magFlow hG hA hR p.2 p.1) :=
  hamFlow_contDiff _ _ _ n

/-- Exact global conservation of magnetic kinetic energy along `magFlow`. -/
theorem magFlow_ham {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    (q : Phase d) (t : ℝ) :
    magHam G A (magFlow hG hA hR t q) = magHam G A q :=
  hamFlow_ham _ _ _ q t

/-- Exact Jacobian determinant `1` for `magFlow` (magnetic Liouville theorem). -/
theorem magFlow_det_one {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    {q : Phase d} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ s ∈ Icc 0 T, ‖(magFlow hG hA hR s q).1‖ ≤ R) :
    (fderiv ℝ (magFlow hG hA hR T) q).det = 1 :=
  det_fderiv_hamFlow _ _ _ hT hq

/-- Exact phase-space Liouville volume preservation for `magFlow`. -/
theorem volume_image_magFlow {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    {S : Set (Phase d)} (hS : MeasurableSet S) {T : ℝ} (hT : 0 ≤ T)
    (hSR : ∀ q ∈ S, ∀ s ∈ Icc 0 T, ‖(magFlow hG hA hR s q).1‖ ≤ R) :
    (volume : Measure (Phase d)) (magFlow hG hA hR T '' S) = volume S :=
  volume_image_hamFlow _ _ _ hS hT hSR

/-- Exact chain rule for `fderiv ℝ (magHam G A) q`. -/
lemma hasFDerivAt_magHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (q : Phase d) :
    HasFDerivAt (magHam G A)
      ((fderiv ℝ (metricHam G) (q.1, q.2 - A q.1)).comp
        ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
          (ContinuousLinearMap.snd ℝ (Ed d) (Ed d) -
            (fderiv ℝ A q.1).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))))) q := by
  have hshift : HasFDerivAt (fun p : Phase d => (p.1, p.2 - A p.1))
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
        (ContinuousLinearMap.snd ℝ (Ed d) (Ed d) -
          (fderiv ℝ A q.1).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)))) q := by
    refine hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub ?_)
    exact (hA.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have hH := ((contDiff_metricHam hG.smooth).differentiable (by simp)
    (q.1, q.2 - A q.1)).hasFDerivAt
  exact hH.comp q hshift

theorem momGrad_magHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (q : Phase d) :
    momGrad (magHam G A) q = G q.1 (q.2 - A q.1) := by
  refine ext_inner_right ℝ fun b => ?_
  rw [inner_momGrad, (hasFDerivAt_magHam hG hA q).fderiv]
  change (fderiv ℝ (metricHam G) (q.1, q.2 - A q.1)) (0, b - fderiv ℝ A q.1 0) = _
  rw [map_zero, sub_zero, ← inner_momGrad, momGrad_metricHam hG]

theorem posGrad_magHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (q : Phase d) :
    posGrad (magHam G A) q =
      posGrad (metricHam G) (q.1, q.2 - A q.1) -
        (ContinuousLinearMap.adjoint (fderiv ℝ A q.1)) (G q.1 (q.2 - A q.1)) := by
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_posGrad, (hasFDerivAt_magHam hG hA q).fderiv]
  change (fderiv ℝ (metricHam G) (q.1, q.2 - A q.1)) (a, 0 - fderiv ℝ A q.1 a) = _
  rw [zero_sub]
  have hsplit : (a, -fderiv ℝ A q.1 a) = (a, (0 : Ed d)) + ((0 : Ed d), -fderiv ℝ A q.1 a) := by
    ext <;> simp
  rw [hsplit, map_add, ← inner_posGrad, ← inner_momGrad, momGrad_metricHam hG,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_neg_right]
  dsimp only
  ring

/-- Velocity along `magFlow` on the energy band inside `closedBall 0 R`: `ẋ = G(x)(ξ - A(x))`. -/
theorem magFlow_velocity {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    {q : Phase d} (hq : magHam G A q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(magFlow hG hA hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => (magFlow hG hA hR s q).1)
      (G (magFlow hG hA hR t q).1 ((magFlow hG hA hR t q).2 - A (magFlow hG hA hR t q).1)) t := by
  have hd := hamFlow_hasDerivAt_field (contDiff_magHam hG.smooth hA) hR
    (isCoerciveOn_magHam hG hA R) hq ht
  have hfst := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd
  exact hfst.congr_deriv (by simp [magFlow, hamField, momGrad_magHam hG hA])

/-- **Exact Curved Lorentz Force Equation:**
along `magFlow`, the kinetic momentum `p(s) := ξ(s) - A(x(s))` satisfies
`p'(t) = lorentzCovec A (x t) (v t) - posGrad (metricHam G) (x t, p t)`
where `v t = G (x t) (p t)` is the velocity. For flat `G = I`, `v'(t) = lorentzCovec A x v`. -/
theorem magFlow_kineticMomentum_hasDerivAt {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    {q : Phase d} (hq : magHam G A q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(magFlow hG hA hR t q).1‖ ≤ R) :
    let qt := magFlow hG hA hR t q
    let pt := qt.2 - A qt.1
    let vt := G qt.1 pt
    HasDerivAt (fun s => (magFlow hG hA hR s q).2 - A (magFlow hG hA hR s q).1)
      (lorentzCovec A qt.1 vt - posGrad (metricHam G) (qt.1, pt)) t := by
  dsimp only
  have hd := hamFlow_hasDerivAt_field (contDiff_magHam hG.smooth hA) hR
    (isCoerciveOn_magHam hG hA R) hq ht
  have hd_x := magFlow_velocity hG hA hR hq ht
  have hd_ξ : HasDerivAt (fun s => (magFlow hG hA hR s q).2)
      (-posGrad (magHam G A) (magFlow hG hA hR t q)) t := by
    have hsnd := (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd
    exact hsnd.congr_deriv (by simp [magFlow, hamField])
  have hd_A : HasDerivAt (fun s => A (magFlow hG hA hR s q).1)
      (fderiv ℝ A (magFlow hG hA hR t q).1
        (G (magFlow hG hA hR t q).1
          ((magFlow hG hA hR t q).2 - A (magFlow hG hA hR t q).1))) t :=
    (hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd_x
  have hsub := hd_ξ.fun_sub hd_A
  convert hsub using 1
  rw [posGrad_magHam hG hA]
  unfold lorentzCovec
  abel

/-- Canonical momentum negation `(x, ξ) ↦ (x, -ξ)`. -/
def magVelFlip (q : Phase d) : Phase d := (q.1, -q.2)

/-- Magnetic time-reversal anti-symmetry of the Hamiltonian (`A ↦ -A`). -/
lemma magHam_velFlip_neg (G : Ed d → Ed d →L[ℝ] Ed d) (A : Ed d → Ed d) (q : Phase d) :
    magHam G (-A) (magVelFlip q) = magHam G A q := by
  unfold magHam magVelFlip
  have h1 : -q.2 - (-A) q.1 = -(q.2 - A q.1) := by simp [Pi.neg_apply]; abel
  rw [h1, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Magnetic time-reversal anti-symmetry of the global flow (`A ↦ -A`, `t ↦ -t`). -/
theorem magFlow_velFlip_neg {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R : ℝ} (hR : 0 < R)
    (q : Phase d) (t : ℝ) :
    magFlow hG hA.neg hR (-t) (magVelFlip q) = magVelFlip (magFlow hG hA hR t q) := by
  -- Show `s ↦ magVelFlip (magFlow hG hA hR (-s) q)` solves the `(-A)` cutoff ODE:
  set γ : ℝ → Phase d := fun s => magVelFlip (magFlow hG hA hR (-s) q)
  have hγ0 : γ 0 = magVelFlip q := by simp [γ, magFlow_zero]
  have hfield : ∀ p : Phase d,
      hamField (magHam G (-A)) (magVelFlip p) =
        (-(hamField (magHam G A) p).1, (hamField (magHam G A) p).2) := fun p => by
    have hAn : ContDiff ℝ (⊤ : ℕ∞) (-A) := hA.neg
    unfold hamField
    rw [momGrad_magHam hG hAn, momGrad_magHam hG hA,
      posGrad_magHam hG hAn, posGrad_magHam hG hA]
    have hpneg : -p.2 - (-A) p.1 = -(p.2 - A p.1) := by simp [Pi.neg_apply]; abel
    have hpos_even : posGrad (metricHam G) (p.1, -(p.2 - A p.1)) =
        posGrad (metricHam G) (p.1, p.2 - A p.1) := by
      refine ext_inner_right ℝ fun a => ?_
      rw [inner_posGrad, inner_posGrad]
      have hev : (fun x => metricHam G (x, -(p.2 - A p.1))) =
          fun x => metricHam G (x, p.2 - A p.1) := by
        funext x; unfold metricHam
        rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
      have hd1 : HasFDerivAt (fun x => metricHam G (x, -(p.2 - A p.1)))
          ((fderiv ℝ (metricHam G) (p.1, -(p.2 - A p.1))).comp
            ((ContinuousLinearMap.id ℝ (Ed d)).prod 0)) p.1 :=
        ((contDiff_metricHam hG.smooth).differentiable (by simp) _).hasFDerivAt.comp p.1
          (hasFDerivAt_id p.1 |>.prodMk (hasFDerivAt_const _ p.1))
      have hd2 : HasFDerivAt (fun x => metricHam G (x, p.2 - A p.1))
          ((fderiv ℝ (metricHam G) (p.1, p.2 - A p.1)).comp
            ((ContinuousLinearMap.id ℝ (Ed d)).prod 0)) p.1 :=
        ((contDiff_metricHam hG.smooth).differentiable (by simp) _).hasFDerivAt.comp p.1
          (hasFDerivAt_id p.1 |>.prodMk (hasFDerivAt_const _ p.1))
      rw [hev] at hd1
      have hEq := congrArg (fun L : Ed d →L[ℝ] ℝ => L a) (hd1.unique hd2)
      simpa using hEq
    have hfneg : fderiv ℝ (-A) p.1 = -(fderiv ℝ A p.1) :=
      ((hA.differentiable (by simp) p.1).hasFDerivAt.neg).fderiv
    refine Prod.ext ?_ ?_
    · simp only [magVelFlip, hpneg, map_neg]
    · simp only [magVelFlip, hpneg, hpos_even, hfneg, map_neg, neg_apply, neg_neg]
  have hcut : ∀ p : Phase d,
      hamCutoffField (magHam G (-A)) hR (magVelFlip p) =
        (-(hamCutoffField (magHam G A) hR p).1, (hamCutoffField (magHam G A) hR p).2) := fun p => by
    unfold hamCutoffField
    rw [magHam_velFlip_neg, hfield p]
    simp [magVelFlip, Prod.smul_mk]
  have hγd : ∀ s : ℝ, HasDerivAt γ (hamCutoffField (magHam G (-A)) hR (γ s)) s := fun s => by
    have hd_flow := hamFlow_hasDerivAt (contDiff_magHam hG.smooth hA) hR
      (isCoerciveOn_magHam hG hA R) q (-s)
    let negR : ℝ → ℝ := fun r => -r
    have hneg_id : HasDerivAt negR (-1) s := (hasDerivAt_id s).neg
    have hcomp : HasDerivAt (fun r : ℝ => magFlow hG hA hR (-r) q)
        ((-1 : ℝ) • hamCutoffField (magHam G A) hR (magFlow hG hA hR (-s) q)) s :=
      (hd_flow.hasFDerivAt.comp_hasDerivAt s hneg_id).congr_deriv (by
        simp [magFlow, ContinuousLinearMap.toSpanSingleton_apply])
    have hflip : HasFDerivAt (magVelFlip : Phase d → Phase d)
        ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
          (-(ContinuousLinearMap.snd ℝ (Ed d) (Ed d)))) (magFlow hG hA hR (-s) q) :=
      hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
    have hdγ := hflip.comp_hasDerivAt s hcomp
    refine hdγ.congr_deriv ?_
    rw [hcut (magFlow hG hA hR (-s) q)]
    ext <;> simp
  have huniq := hamFlow_unique (contDiff_magHam hG.smooth hA.neg) hR
    (isCoerciveOn_magHam hG hA.neg R) hγ0 hγd (-t)
  simpa [γ, magFlow, neg_neg] using huniq.symm

end MagneticFlow

/-! ## Section 2: Exact Magnetic Gauge Invariance `(G, A) ~ (G, A + ∇ψ)` & Boundary Action -/

section MagneticGauge

variable {d : ℕ}

/-- Symplectic phase-space gauge shift `(x, ξ) ↦ (x, ξ + ∇ψ(x))`. -/
noncomputable def magGaugeShift (ψ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.1, q.2 + gradient ψ q.1)

lemma magHam_add_gradient (G : Ed d → Ed d →L[ℝ] Ed d) (A : Ed d → Ed d) (ψ : Ed d → ℝ)
    (q : Phase d) :
    magHam G (fun x => A x + gradient ψ x) (magGaugeShift ψ q) = magHam G A q := by
  unfold magHam magGaugeShift
  have hsub : q.2 + gradient ψ q.1 - (A q.1 + gradient ψ q.1) = q.2 - A q.1 := by abel
  rw [hsub]

lemma lorentzForm_add_gradient {A : Ed d → Ed d} (hA : ContDiff ℝ 1 A)
    {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 2 ψ) (x u v : Ed d) :
    lorentzForm (fun y => A y + gradient ψ y) x u v = lorentzForm A x u v := by
  have hdA : DifferentiableAt ℝ A x := hA.differentiable (by simp) x
  have hdG : DifferentiableAt ℝ (gradient ψ) x :=
    (contDiff_gradient (n := 1) hψ).differentiable (by simp) x
  have hfd : fderiv ℝ (fun y => A y + gradient ψ y) x =
      fderiv ℝ A x + fderiv ℝ (gradient ψ) x := (hdA.hasFDerivAt.fun_add hdG.hasFDerivAt).fderiv
  have h0 := lorentzForm_gradient_eq_zero hψ x u v
  unfold lorentzForm at h0 ⊢
  rw [hfd, add_apply, add_apply, inner_add_left, inner_add_left]
  linarith

/-- **Exact Global Magnetic Flow Gauge Conjugacy (`(G, A) ~ (G, A + ∇ψ)`):**
adding any smooth gradient `∇ψ` to the magnetic vector potential conjugates the global cutoff
magnetic flow by `magGaugeShift ψ` for ALL times `t` and ALL phase-space points `q`. -/
theorem magFlow_add_gradient {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {ψ : Ed d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    magFlow hG (hA.add (contDiff_gradient hψ)) hR t (magGaugeShift ψ q) =
      magGaugeShift ψ (magFlow hG hA hR t q) := by
  set A' : Ed d → Ed d := fun x => A x + gradient ψ x
  have hA' : ContDiff ℝ (⊤ : ℕ∞) A' := hA.add (contDiff_gradient hψ)
  set γ : ℝ → Phase d := fun s => magGaugeShift ψ (magFlow hG hA hR s q)
  have hγ0 : γ 0 = magGaugeShift ψ q := by simp [γ, magFlow_zero]
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hGgrad : ContDiff ℝ (⊤ : ℕ∞) (gradient ψ) := contDiff_gradient hψ
  have hshift_deriv : ∀ p : Phase d, ∀ v : Phase d,
      HasFDerivAt (magGaugeShift ψ)
        ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
          (ContinuousLinearMap.snd ℝ (Ed d) (Ed d) +
            (fderiv ℝ (gradient ψ) p.1).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)))) p :=
    fun p _ => hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
      ((hGgrad.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst))
  have hfield_conj : ∀ p : Phase d,
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
        (ContinuousLinearMap.snd ℝ (Ed d) (Ed d) +
          (fderiv ℝ (gradient ψ) p.1).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))))
        (hamField (magHam G A) p) =
      hamField (magHam G A') (magGaugeShift ψ p) := fun p => by
    unfold hamField
    rw [momGrad_magHam hG hA, momGrad_magHam hG hA',
      posGrad_magHam hG hA, posGrad_magHam hG hA']
    have hsub : p.2 + gradient ψ p.1 - A' p.1 = p.2 - A p.1 := by simp [A']
    have hfdA' : fderiv ℝ A' p.1 = fderiv ℝ A p.1 + fderiv ℝ (gradient ψ) p.1 :=
      ((hA.differentiable (by simp) p.1).hasFDerivAt.fun_add
        (hGgrad.differentiable (by simp) p.1).hasFDerivAt).fderiv
    have hadj_grad : ContinuousLinearMap.adjoint (fderiv ℝ (gradient ψ) p.1) =
        fderiv ℝ (gradient ψ) p.1 := by
      apply ContinuousLinearMap.ext; intro u
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (fderiv_gradient_selfAdjoint hψ2 p.1 u v).symm
    refine Prod.ext ?_ ?_
    · simp [magGaugeShift, hsub]
    · change -(posGrad (metricHam G) (p.1, p.2 - A p.1) -
          (ContinuousLinearMap.adjoint (fderiv ℝ A p.1)) (G p.1 (p.2 - A p.1))) +
          fderiv ℝ (gradient ψ) p.1 (G p.1 (p.2 - A p.1)) = _
      simp only [magGaugeShift, hsub, hfdA', map_add, add_apply, hadj_grad]
      abel
  have hγd : ∀ s : ℝ, HasDerivAt γ (hamCutoffField (magHam G A') hR (γ s)) s := fun s => by
    have hd_flow := hamFlow_hasDerivAt (contDiff_magHam hG.smooth hA) hR
      (isCoerciveOn_magHam hG hA R) q s
    have hcomp := (hshift_deriv (magFlow hG hA hR s q) 0).comp_hasDerivAt s hd_flow
    refine hcomp.congr_deriv ?_
    unfold hamCutoffField
    have hfc := hfield_conj (magFlow hG hA hR s q)
    have hham : magHam G A' (γ s) = magHam G A (magFlow hG hA hR s q) :=
      magHam_add_gradient G A ψ (magFlow hG hA hR s q)
    dsimp only [magFlow] at hfc hham ⊢
    rw [map_smul, hfc, hham]
    simp [γ, magFlow, magGaugeShift]
  have huniq := hamFlow_unique (contDiff_magHam hG.smooth hA') hR
    (isCoerciveOn_magHam hG hA' R) hγ0 hγd t
  exact huniq.symm

/-- Identical spatial magnetic geodesic curves under gauge transformation `A ↦ A + ∇ψ`. -/
theorem magFlow_fst_add_gradient {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {A : Ed d → Ed d} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {ψ : Ed d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    (magFlow hG (hA.add (contDiff_gradient hψ)) hR t (magGaugeShift ψ q)).1 =
      (magFlow hG hA hR t q).1 := by
  rw [magFlow_add_gradient hG hA hψ hR t q]; rfl

/-- Mañé magnetic action of a `C¹` curve `γ` at kinetic energy `½`:
`𝔸_{g, A}(γ) = L_g(γ) + ∫_a^b ⟪A(γ(t)), γ'(t)⟫ dt`. -/
noncomputable def magCurveAction (g : AnisoMatR d) (A : Ed d → Ed d)
    (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  riemCurveLen g γ a b + ∫ t in a..b, ⟪A (γ t), deriv γ t⟫

/-- Magnetic boundary action function `𝔸_{g, A}(p, q) = inf_{γ : p → q} 𝔸_{g, A}(γ)`. -/
noncomputable def magBoundaryAction (Ω : Set (Ed d)) (g : AnisoMatR d) (A : Ed d → Ed d)
    (p q : Ed d) : ℝ :=
  sInf ((fun γ => magCurveAction g A γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

/-- Pullback of a 1-form / vector field `A` by a diffeomorphism `Φ`:
`(Φ^* A)(x) := (DΦ(x))* (A (Φ x))`. -/
noncomputable def pullbackVecField (Φ : Ed d → Ed d) (A : Ed d → Ed d) (x : Ed d) : Ed d :=
  ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (A (Φ x))

lemma magCurveAction_pullback_eq {Φ : Ed d → Ed d} {g : AnisoMatR d} {A : Ed d → Ed d}
    {γ : ℝ → Ed d} {a b : ℝ} (hΦ : ContDiff ℝ 1 Φ) (hγ : ContDiff ℝ 1 γ) :
    magCurveAction (pullbackMetric Φ g) (pullbackVecField Φ A) γ a b =
      magCurveAction g A (Φ ∘ γ) a b := by
  unfold magCurveAction
  rw [riemCurveLen_pullback_eq hΦ hγ]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd : deriv (Φ ∘ γ) t = fderiv ℝ Φ (γ t) (deriv γ t) :=
    ((hΦ.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv
  rw [Function.comp_apply, hd, pullbackVecField, ContinuousLinearMap.adjoint_inner_left]

lemma magCurveAction_add_gradient (g : AnisoMatR d) {A : Ed d → Ed d} (hA : Continuous A)
    {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 1 ψ) {γ : ℝ → Ed d} (hγ : ContDiff ℝ 1 γ) (a b : ℝ) :
    magCurveAction g (fun x => A x + gradient ψ x) γ a b =
      magCurveAction g A γ a b + (ψ (γ b) - ψ (γ a)) := by
  unfold magCurveAction
  have hγd : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have h1c : Continuous (fun t => ⟪A (γ t), deriv γ t⟫) :=
    (hA.comp hγ.continuous).inner hγd
  have h2c : Continuous (fun t => ⟪gradient ψ (γ t), deriv γ t⟫) :=
    (((contDiff_gradient (n := 0) hψ).continuous).comp hγ.continuous).inner hγd
  have hsplit : (∫ t in a..b, ⟪A (γ t) + gradient ψ (γ t), deriv γ t⟫) =
      (∫ t in a..b, ⟪A (γ t), deriv γ t⟫) + ∫ t in a..b, ⟪gradient ψ (γ t), deriv γ t⟫ := by
    simp_rw [inner_add_left]
    exact intervalIntegral.integral_add (h1c.intervalIntegrable a b) (h2c.intervalIntegrable a b)
  have hftc : (∫ t in a..b, ⟪gradient ψ (γ t), deriv γ t⟫) = ψ (γ b) - ψ (γ a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ (γ t)) (fun t _ => ?_)
      (h2c.intervalIntegrable a b)
    have hcomp := (hψ.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt
    rwa [← inner_gradient ψ (γ t) (deriv γ t)] at hcomp
  rw [hsplit, hftc]; ring

/-- Exact magnetic boundary action invariance under `A ↦ A + ∇ψ` when `ψ p = 0 ∧ ψ q = 0`. -/
theorem magBoundaryAction_add_gradient {Ω : Set (Ed d)} {g : AnisoMatR d}
    {A : Ed d → Ed d} (hA : Continuous A) {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {p q : Ed d} (hp : ψ p = 0) (hq : ψ q = 0) :
    magBoundaryAction Ω g (fun x => A x + gradient ψ x) p q = magBoundaryAction Ω g A p q := by
  unfold magBoundaryAction
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨γ, hγ, ?_⟩
    rw [magCurveAction_add_gradient g hA hψ hγ.2.2.2 0 1, hγ.1, hγ.2.1, hp, hq, sub_self, add_zero]
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨γ, hγ, ?_⟩
    rw [magCurveAction_add_gradient g hA hψ hγ.2.2.2 0 1, hγ.1, hγ.2.1, hp, hq, sub_self, add_zero]

/-- **Full `Diff₀(Ω) ⋉ C¹₀(Ω)` Magnetic Boundary Rigidity Gauge Invariance:**
for any diffeomorphism `Φ` fixing `Ω` and boundary endpoints `p, q`, and any `C¹` gauge potential
`ψ` vanishing at `p, q`, `(Φ^* g, Φ^* A + ∇ψ)` and `(g, A)` have IDENTICAL magnetic boundary
action `𝔸(p, q)`. -/
theorem magBoundaryAction_pullback_gauge_invariance {Ω : Set (Ed d)}
    {Φ Ψ : Ed d → Ed d} {g : AnisoMatR d} {A : Ed d → Ed d} {ψ : Ed d → ℝ} {p q : Ed d}
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ) (hA : Continuous A) (hψ : ContDiff ℝ 1 ψ)
    (hleft : ∀ x, Ψ (Φ x) = x) (hright : ∀ y, Φ (Ψ y) = y)
    (hΩ : ∀ x, x ∈ Ω ↔ Φ x ∈ Ω) (hp : Φ p = p) (hq : Φ q = q)
    (hψp : ψ p = 0) (hψq : ψ q = 0) :
    magBoundaryAction Ω (pullbackMetric Φ g)
      (fun x => pullbackVecField Φ A x + gradient ψ x) p q =
      magBoundaryAction Ω g A p q := by
  have hpull_cont : Continuous (pullbackVecField Φ A) := by
    have hfd_c : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
    have hadj_c : Continuous (fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Ed d) (F := Ed d)).continuous.comp hfd_c
    exact hadj_c.clm_apply (hA.comp hΦ.continuous)
  rw [magBoundaryAction_add_gradient hpull_cont hψ hψp hψq]
  unfold magBoundaryAction
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, ⟨h0, h1, hmem, hγ⟩, rfl⟩
    refine ⟨Φ ∘ γ, ⟨?_, ?_, ?_, hΦ.comp hγ⟩, (magCurveAction_pullback_eq hΦ hγ).symm⟩
    · simp [h0, hp]
    · simp [h1, hq]
    · intro t ht; exact (hΩ (γ t)).mp (hmem t ht)
  · rintro ⟨η, ⟨h0, h1, hmem, hη⟩, rfl⟩
    have hγc : ContDiff ℝ 1 (Ψ ∘ η) := hΨ.comp hη
    refine ⟨Ψ ∘ η, ⟨?_, ?_, ?_, hγc⟩, ?_⟩
    · calc Ψ (η 0) = Ψ (Φ p) := by rw [h0, hp]
        _ = p := hleft p
    · calc Ψ (η 1) = Ψ (Φ q) := by rw [h1, hq]
        _ = q := hleft q
    · intro t ht; exact (hΩ (Ψ (η t))).mpr (by rw [hright]; exact hmem t ht)
    · rw [magCurveAction_pullback_eq hΦ hγc]
      have hcomp : Φ ∘ (Ψ ∘ η) = η := by funext t; exact hright (η t)
      rw [hcomp]

end MagneticGauge

/-! ## Section 3: Exact Curved 2D Magnetic Pestov Identity, `(f, α)` Stability & 3D Potential -/

section MagneticPestov

private lemma mk3_eq_lin' (x y θ : ℝ) :
    mk3 x y θ = x • b3 0 + y • b3 1 + θ • b3 2 := by
  ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]

private lemma mk2_eq_lin' (x y : ℝ) : mk2 x y = x • e2 0 + y • e2 1 := by
  ext j; fin_cases j <;> simp [mk2, e2]

private lemma continuous_mk3_prod' :
    Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
      fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 :=
    funext fun p => mk3_eq_lin' p.1.1 p.1.2 p.2
  rw [heq]; fun_prop

private lemma continuous_mk2_prod' : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 :=
    funext fun p => mk2_eq_lin' p.1 p.2
  rw [heq]; fun_prop

private lemma contDiff_dR_mag {n : ℕ} {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) (j : Fin 3) :
    ContDiff ℝ n (dR j u) := by
  have h1 : ContDiff ℝ n (fderiv ℝ u) := hu.fderiv_right (m := (n : ℕ∞)) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp h1

private lemma contDiff_d2_mag {n : ℕ} {f : R2 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (k : Fin 2) :
    ContDiff ℝ n (d2 k f) := by
  have h1 : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (m := (n : ℕ∞)) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (e2 k)).contDiff.comp h1

private lemma dR_add_mag {u v : R3 → ℝ} {p : R3}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z + v z) p = dR j u p + dR j v p := by
  unfold dR
  have h := (hu.hasFDerivAt.fun_add hv.hasFDerivAt).fderiv
  rw [h]; rfl

private lemma dR_mul_mag {u v : R3 → ℝ} {p : R3}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (j : Fin 3) :
    dR j (fun z => u z * v z) p = dR j u p * v p + u p * dR j v p := by
  unfold dR
  have h := (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dR_neg_mag (u : R3 → ℝ) (p : R3) (j : Fin 3) :
    dR j (fun z => -u z) p = -dR j u p := by
  unfold dR; rw [fderiv_fun_neg]; rfl

private lemma dR_comp_xy2_2 {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) (p : R3) :
    dR 2 (fun z => f (xy2 z)) p = 0 := by
  unfold dR
  have hxy : HasFDerivAt xy2 (fderiv ℝ xy2 p) p :=
    (contDiff_xy2.differentiable (by simp) p).hasFDerivAt
  have hc := ((hf.differentiable (by simp) (xy2 p)).hasFDerivAt.comp p hxy).fderiv
  rw [show (fun z => f (xy2 z)) = f ∘ xy2 from rfl, hc, ContinuousLinearMap.comp_apply]
  have hb2 : fderiv ℝ xy2 p (b3 2) = 0 := by
    have hline : HasDerivAt (fun s : ℝ => xy2 (p + s • b3 2)) (fderiv ℝ xy2 p (b3 2)) 0 := by
      have hl : HasDerivAt (fun s : ℝ => p + s • b3 2) (b3 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add p
      exact (by simpa using hxy : HasFDerivAt xy2 _ (p + (0 : ℝ) • b3 2)).comp_hasDerivAt 0 hl
    have hconst : (fun s : ℝ => xy2 (p + s • b3 2)) = fun _ => xy2 p := by
      funext s; ext k; fin_cases k <;> simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const (0 : ℝ) (xy2 p))
  rw [hb2, map_zero]

private lemma smInner_symm_mag (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ f g = smInner L μ g f := by
  unfold smInner
  refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun θ _ => by ring

private lemma smInner_neg_left_mag (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) :
    smInner L μ (fun p => -f p) g = -smInner L μ f g := by
  unfold smInner
  have h1 : ∀ x y : ℝ, (∫ θ in (-Real.pi)..Real.pi,
      (-f (mk3 x y θ)) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) =
      -(∫ θ in (-Real.pi)..Real.pi,
        f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun x y => by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  simp_rw [h1, intervalIntegral.integral_neg]

private lemma smInner_add_left_mag {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f₁ f₂ g : R3 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    smInner L μ (fun p => f₁ p + f₂ p) g = smInner L μ f₁ g + smInner L μ f₂ g := by
  unfold smInner
  have hint_θ : ∀ (h : R3 → ℝ), Continuous h → ∀ x y : ℝ,
      IntervalIntegrable (fun θ => h (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
        volume (-Real.pi) Real.pi := fun h hh x y => by
    have hm : Continuous (fun θ : ℝ => mk3 x y θ) :=
      continuous_mk3_prod'.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
    exact (((hh.comp hm).mul (hg.comp hm)).mul continuous_const).intervalIntegrable _ _
  have hcont_xy : ∀ (h : R3 → ℝ), Continuous h →
      Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        h (mk3 q.1 q.2 θ) * g (mk3 q.1 q.2 θ) * Real.exp (2 * μ (mk2 q.1 q.2))) := fun h hh => by
    have h3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        h (mk3 p.1.1 p.1.2 p.2) * g (mk3 p.1.1 p.1.2 p.2) *
          Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
      ((hh.comp continuous_mk3_prod').mul (hg.comp continuous_mk3_prod')).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (hμ.comp (continuous_mk2_prod'.comp continuous_fst))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3
      (-Real.pi) Real.pi
  have hθ_eq : ∀ x y : ℝ, (∫ θ in (-Real.pi)..Real.pi,
      (f₁ (mk3 x y θ) + f₂ (mk3 x y θ)) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) =
      (∫ θ in (-Real.pi)..Real.pi, f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      (∫ θ in (-Real.pi)..Real.pi, f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    fun x y => by
      have hring : (fun θ => (f₁ (mk3 x y θ) + f₂ (mk3 x y θ)) * g (mk3 x y θ) *
          Real.exp (2 * μ (mk2 x y))) =
          fun θ => f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) +
            f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) :=
        funext fun θ => by ring
      rw [hring, intervalIntegral.integral_add (hint_θ f₁ hf₁ x y) (hint_θ f₂ hf₂ x y)]
  simp_rw [hθ_eq]
  have h1c := hcont_xy f₁ hf₁
  have h2c := hcont_xy f₂ hf₂
  have hy_eq : ∀ x : ℝ, (∫ y in (-L / 2)..(L / 2),
      ((∫ θ in (-Real.pi)..Real.pi, f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
       (∫ θ in (-Real.pi)..Real.pi, f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))))) =
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        f₁ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        f₂ (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun x =>
    intervalIntegral.integral_add
      ((h1c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((h2c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hy_eq]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1c
      (-L / 2) (L / 2)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2c
      (-L / 2) (L / 2)).intervalIntegrable _ _)

private lemma smInner_add_right_mag {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g₁ g₂ : R3 → ℝ} (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    smInner L μ f (fun p => g₁ p + g₂ p) = smInner L μ f g₁ + smInner L μ f g₂ := by
  rw [smInner_symm_mag, smInner_add_left_mag hμ hg₁ hg₂ hf,
    smInner_symm_mag L μ g₁ f, smInner_symm_mag L μ g₂ f]

private lemma smNormSq_add_mag {L : ℝ} {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    smNormSq L μ (fun p => f p + g p) =
      smNormSq L μ f + 2 * smInner L μ f g + smNormSq L μ g := by
  unfold smNormSq
  have hfg : Continuous (fun p => f p + g p) := hf.add hg
  rw [smInner_add_left_mag hμ hf hg hfg,
    smInner_add_right_mag hμ hf hf hg, smInner_add_right_mag hμ hg hf hg,
    smInner_symm_mag L μ g f]
  ring

private lemma smNormSq_nonneg_mag {L : ℝ} (hL : 0 < L) (μ : R2 → ℝ) (f : R3 → ℝ) :
    0 ≤ smNormSq L μ f := by
  unfold smNormSq smInner
  refine intervalIntegral.integral_nonneg (by linarith) fun x _ =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => ?_
  exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le

private lemma smWeightedSq_le_of_bound {L κ : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {w f : R3 → ℝ} (hw : Continuous w) (hf : Continuous f)
    (hle : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, w (mk3 x y θ) ≤ κ) :
    smWeightedSq L μ w f ≤ κ * smNormSq L μ f := by
  unfold smWeightedSq smNormSq smInner
  have hstep1 : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        w (mk3 x y θ) * f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) ≤
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        κ * (f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := by
    intro x hx
    have hcont_f : ∀ (g : R3 → ℝ), Continuous g →
        Continuous (fun y : ℝ => ∫ θ in (-Real.pi)..Real.pi,
          g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun g hg => by
      have h2 : Continuous (fun p : ℝ × ℝ => g (mk3 x p.1 p.2) * Real.exp (2 * μ (mk2 x p.1))) :=
        (hg.comp (continuous_mk3_prod'.comp ((continuous_const.prodMk continuous_fst).prodMk
          continuous_snd))).mul (Real.continuous_exp.comp (continuous_const.mul
            (hμ.comp (continuous_mk2_prod'.comp (continuous_const.prodMk continuous_fst)))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2
        (-Real.pi) Real.pi
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hcont_f (fun p => w p * f p * f p) ((hw.mul hf).mul hf)).intervalIntegrable _ _)
      ((hcont_f (fun p => κ * (f p * f p)) (continuous_const.mul (hf.mul hf))).intervalIntegrable
        _ _ |>.congr fun y => by simp [mul_assoc]) fun y hy => ?_
    have hm : Continuous (fun θ : ℝ => mk3 x y θ) :=
      continuous_mk3_prod'.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((((hw.comp hm).mul (hf.comp hm)).mul (hf.comp hm)).mul continuous_const
        |>.intervalIntegrable _ _)
      ((continuous_const.mul (((hf.comp hm).mul (hf.comp hm)).mul continuous_const))
        |>.intervalIntegrable _ _) fun θ hθ => ?_
    have hnn : 0 ≤ f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) :=
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    have hbd := hle x hx y hy θ hθ
    calc w (mk3 x y θ) * f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))
        = w (mk3 x y θ) * (f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := by ring
      _ ≤ κ * (f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
          mul_le_mul_of_nonneg_right hbd hnn
  have hcont_L : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      w (mk3 x y θ) * f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := by
    have hxy : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        w (mk3 q.1 q.2 θ) * f (mk3 q.1 q.2 θ) * f (mk3 q.1 q.2 θ) *
          Real.exp (2 * μ (mk2 q.1 q.2))) := by
      have h3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          w (mk3 p.1.1 p.1.2 p.2) * f (mk3 p.1.1 p.1.2 p.2) * f (mk3 p.1.1 p.1.2 p.2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        (((hw.comp continuous_mk3_prod').mul (hf.comp continuous_mk3_prod')).mul
          (hf.comp continuous_mk3_prod')).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hμ.comp (continuous_mk2_prod'.comp continuous_fst))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3
        (-Real.pi) Real.pi
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hxy
      (-L / 2) (L / 2)
  have hcont_R : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      κ * (f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))) := by
    have hxy : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        κ * (f (mk3 q.1 q.2 θ) * f (mk3 q.1 q.2 θ) * Real.exp (2 * μ (mk2 q.1 q.2)))) := by
      have h3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          κ * (f (mk3 p.1.1 p.1.2 p.2) * f (mk3 p.1.1 p.1.2 p.2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2)))) :=
        continuous_const.mul (((hf.comp continuous_mk3_prod').mul
          (hf.comp continuous_mk3_prod')).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hμ.comp (continuous_mk2_prod'.comp continuous_fst)))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3
        (-Real.pi) Real.pi
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hxy
      (-L / 2) (L / 2)
  have hfinal := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    (hcont_L.intervalIntegrable _ _) (hcont_R.intervalIntegrable _ _) hstep1
  have hpull : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      κ * (f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))) =
      κ * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := by
    simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
  exact hfinal.trans_eq hpull

/-- 2D isothermal magnetic geodesic vector field `X_λ u = X_μ u + λ(x, y) V u`. -/
noncomputable def magVfX (μ lam : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  vfX μ u p + lam (xy2 p) * vfV u p

/-- Magnetic Gaussian curvature `K_mag(x, y, θ) = K(x, y) - (X_⊥ λ)(x, y, θ) + λ(x, y)²`
(Dairbekov–Paternain–Stefanov–Uhlmann 2007). -/
noncomputable def magCurv2D (μ lam : R2 → ℝ) (p : R3) : ℝ :=
  gaussCurv2D μ (xy2 p) - vfXperp μ (fun z => lam (xy2 z)) p + (lam (xy2 p)) ^ 2

private lemma contDiff_vfX_mag {n : ℕ} {μ : R2 → ℝ} (hμ : ContDiff ℝ (n + 1 : ℕ) μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (vfX μ u) := by
  have hE : ContDiff ℝ n (fun z : R3 => Real.exp (-μ (xy2 z))) :=
    (((hμ.of_le (by norm_cast; omega)).comp (contDiff_xy2.of_le le_top)).neg).exp
  have hc : ContDiff ℝ n (fun z : R3 => Real.cos (z 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs : ContDiff ℝ n (fun z : R3 => Real.sin (z 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hμ0 : ContDiff ℝ n (fun z : R3 => d2 0 μ (xy2 z)) :=
    (contDiff_d2_mag hμ 0).comp (contDiff_xy2.of_le le_top)
  have hμ1 : ContDiff ℝ n (fun z : R3 => d2 1 μ (xy2 z)) :=
    (contDiff_d2_mag hμ 1).comp (contDiff_xy2.of_le le_top)
  exact hE.mul (((hc.mul (contDiff_dR_mag hu 0)).add (hs.mul (contDiff_dR_mag hu 1))).add
    (((hμ0.neg.mul hs).add (hμ1.mul hc)).mul (contDiff_dR_mag hu 2)))

private lemma contDiff_vfXperp_mag {n : ℕ} {μ : R2 → ℝ} (hμ : ContDiff ℝ (n + 1 : ℕ) μ)
    {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (vfXperp μ u) := by
  have hE : ContDiff ℝ n (fun z : R3 => Real.exp (-μ (xy2 z))) :=
    (((hμ.of_le (by norm_cast; omega)).comp (contDiff_xy2.of_le le_top)).neg).exp
  have hc : ContDiff ℝ n (fun z : R3 => Real.cos (z 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs : ContDiff ℝ n (fun z : R3 => Real.sin (z 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hμ0 : ContDiff ℝ n (fun z : R3 => d2 0 μ (xy2 z)) :=
    (contDiff_d2_mag hμ 0).comp (contDiff_xy2.of_le le_top)
  have hμ1 : ContDiff ℝ n (fun z : R3 => d2 1 μ (xy2 z)) :=
    (contDiff_d2_mag hμ 1).comp (contDiff_xy2.of_le le_top)
  exact hE.mul ((((hs.neg.mul (contDiff_dR_mag hu 0)).add (hc.mul (contDiff_dR_mag hu 1)))).sub
    (((hμ0.mul hc).add (hμ1.mul hs)).mul (contDiff_dR_mag hu 2)))

private lemma contDiff_magVfX {n : ℕ} {μ : R2 → ℝ} (hμ : ContDiff ℝ (n + 1 : ℕ) μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ n lam)
    {u : R3 → ℝ} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (magVfX μ lam u) :=
  (contDiff_vfX_mag hμ hu).add ((hlam.comp (contDiff_xy2.of_le le_top)).mul (contDiff_dR_mag hu 2))

private lemma contDiff_magCurv2D {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam) :
    Continuous (magCurv2D μ lam) := by
  have hK : Continuous (fun p : R3 => gaussCurv2D μ (xy2 p)) := by
    have hμ00 : ContDiff ℝ 1 (d2 0 (d2 0 μ)) := contDiff_d2_mag (contDiff_d2_mag hμ 0) 0
    have hμ11 : ContDiff ℝ 1 (d2 1 (d2 1 μ)) := contDiff_d2_mag (contDiff_d2_mag hμ 1) 1
    have h1 : ContDiff ℝ 1 (gaussCurv2D μ) :=
      ((contDiff_const.mul (hμ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).exp.neg).mul
        (hμ00.add hμ11)
    exact (h1.continuous).comp contDiff_xy2.continuous
  have hXplam : Continuous (vfXperp μ (fun z => lam (xy2 z))) :=
    (contDiff_vfXperp_mag (n := 0) (hμ.of_le (by norm_num))
      ((hlam.of_le (by norm_num)).comp (contDiff_xy2.of_le le_top))).continuous
  have hlamc : Continuous (fun p : R3 => (lam (xy2 p)) ^ 2) :=
    (hlam.continuous.comp contDiff_xy2.continuous).pow 2
  exact (hK.sub hXplam).add hlamc

/-- Exact magnetic commutator `[V, X_λ] u = X_⊥ u`. -/
theorem mag_comm_VX {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {lam : R2 → ℝ} (hlam : ContDiff ℝ 1 lam)
    {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (p : R3) :
    vfV (magVfX μ lam u) p - magVfX μ lam (vfV u) p = vfXperp μ u p := by
  have hX : DifferentiableAt ℝ (vfX μ u) p :=
    (contDiff_vfX_mag (n := 1) hμ hu).differentiable (by simp) p
  have hL : DifferentiableAt ℝ (fun z => lam (xy2 z)) p :=
    (hlam.comp (contDiff_xy2.of_le le_top)).differentiable (by simp) p
  have hV : DifferentiableAt ℝ (vfV u) p :=
    (contDiff_dR_mag (n := 1) hu 2).differentiable (by simp) p
  have hVlam : dR 2 (fun z => lam (xy2 z)) p = 0 := dR_comp_xy2_2 hlam p
  have h1 : vfV (magVfX μ lam u) p = vfV (vfX μ u) p + lam (xy2 p) * vfV (vfV u) p := by
    change dR 2 (fun z => vfX μ u z + lam (xy2 z) * vfV u z) p = _
    rw [dR_add_mag hX (hL.fun_mul hV) 2, dR_mul_mag hL hV 2, hVlam, zero_mul, zero_add]
    rfl
  rw [h1]
  unfold magVfX
  linarith [isothermal_comm_VX hμ hu p]

/-- Exact magnetic commutator `[V, X_⊥] u = -X_λ u + λ V u`. -/
theorem mag_comm_VXperp {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) (lam : R2 → ℝ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (p : R3) :
    vfV (vfXperp μ u) p - vfXperp μ (vfV u) p = -magVfX μ lam u p + lam (xy2 p) * vfV u p := by
  unfold magVfX
  linarith [isothermal_comm_VXperp hμ hu p]

/-- Exact magnetic commutator `[X_λ, X_⊥] u = K_mag V u - λ X_λ u`. -/
theorem mag_comm_XXperp {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {lam : R2 → ℝ} (hlam : ContDiff ℝ 1 lam)
    {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (p : R3) :
    magVfX μ lam (vfXperp μ u) p - vfXperp μ (magVfX μ lam u) p =
      magCurv2D μ lam p * vfV u p - lam (xy2 p) * magVfX μ lam u p := by
  have hX : DifferentiableAt ℝ (vfX μ u) p :=
    (contDiff_vfX_mag (n := 1) hμ hu).differentiable (by simp) p
  have hL : DifferentiableAt ℝ (fun z => lam (xy2 z)) p :=
    (hlam.comp (contDiff_xy2.of_le le_top)).differentiable (by simp) p
  have hV : DifferentiableAt ℝ (vfV u) p :=
    (contDiff_dR_mag (n := 1) hu 2).differentiable (by simp) p
  have hVlam : dR 2 (fun z => lam (xy2 z)) p = 0 := dR_comp_xy2_2 hlam p
  have hXp_add : vfXperp μ (magVfX μ lam u) p =
      vfXperp μ (vfX μ u) p + vfXperp μ (fun z => lam (xy2 z)) p * vfV u p +
        lam (xy2 p) * vfXperp μ (vfV u) p := by
    unfold magVfX vfXperp
    rw [dR_add_mag hX (hL.fun_mul hV) 0, dR_add_mag hX (hL.fun_mul hV) 1,
      dR_add_mag hX (hL.fun_mul hV) 2,
      dR_mul_mag hL hV 0, dR_mul_mag hL hV 1, dR_mul_mag hL hV 2, hVlam]
    ring
  unfold magVfX at hXp_add ⊢
  unfold magCurv2D
  rw [hXp_add]
  have h1 := isothermal_comm_XXperp hμ hu p
  have h2 := isothermal_comm_VXperp hμ hu p
  linear_combination h1 + lam (xy2 p) * h2

/-- Skew-adjointness of `X_λ = X_μ + λ V` in the Liouville inner product `smInner L μ`. -/
theorem smInner_magVfX_skew (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ 1 lam)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_per : ∀ x y θ, f (mk3 x y (θ + 2 * Real.pi)) = f (mk3 x y θ))
    (hg_per : ∀ x y θ, g (mk3 x y (θ + 2 * Real.pi)) = g (mk3 x y θ))
    (hvx : ∀ y θ, f (mk3 (L / 2) y θ) * g (mk3 (L / 2) y θ) = 0 ∧
      f (mk3 (-L / 2) y θ) * g (mk3 (-L / 2) y θ) = 0)
    (hvy : ∀ x θ, f (mk3 x (L / 2) θ) * g (mk3 x (L / 2) θ) = 0 ∧
      f (mk3 x (-L / 2) θ) * g (mk3 x (-L / 2) θ) = 0) :
    smInner L μ (magVfX μ lam f) g = -smInner L μ f (magVfX μ lam g) := by
  have hX := smInner_X_skew L hμ hf hg
    (fun x y θ => by rw [hf_per, hg_per]) hvx hvy
  have hLc : ContDiff ℝ 1 (fun z : R3 => lam (xy2 z)) := hlam.comp (contDiff_xy2.of_le le_top)
  have hV := smInner_V_skew L (hμ.of_le (by norm_num)) hf (hLc.mul hg) hf_per
    (fun x y θ => by simp [xy2, hg_per])
  have hVlam : ∀ p : R3, vfV (fun z => lam (xy2 z) * g z) p = lam (xy2 p) * vfV g p := fun p => by
    unfold vfV
    rw [dR_mul_mag (hLc.differentiable (by simp) p) (hg.differentiable (by simp) p) 2,
      dR_comp_xy2_2 hlam p, zero_mul, zero_add]
  have h1 : smInner L μ (fun p => lam (xy2 p) * vfV f p) g =
      smInner L μ (vfV f) (fun p => lam (xy2 p) * g p) := by
    unfold smInner
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  have h2 : smInner L μ f (vfV (fun p => lam (xy2 p) * g p)) =
      smInner L μ f (fun p => lam (xy2 p) * vfV g p) := by
    unfold smInner
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by rw [hVlam]
  have hVf_c : Continuous (vfV f) := (contDiff_dR_mag (n := 0) hf 2).continuous
  have hVg_c : Continuous (vfV g) := (contDiff_dR_mag (n := 0) hg 2).continuous
  have hXf_c : Continuous (vfX μ f) :=
    (contDiff_vfX_mag (n := 0) (hμ.of_le (by norm_num)) hf).continuous
  have hXg_c : Continuous (vfX μ g) :=
    (contDiff_vfX_mag (n := 0) (hμ.of_le (by norm_num)) hg).continuous
  have hLVf_c : Continuous (fun p => lam (xy2 p) * vfV f p) := hLc.continuous.mul hVf_c
  have hLVg_c : Continuous (fun p => lam (xy2 p) * vfV g p) := hLc.continuous.mul hVg_c
  unfold magVfX
  rw [smInner_add_left_mag hμ.continuous hXf_c hLVf_c hg.continuous,
    smInner_add_right_mag hμ.continuous hf.continuous hXg_c hLVg_c,
    hX, h1, hV, h2]
  ring

/-- **EXACT Curved 2D Magnetic Pestov Identity (Dairbekov–Paternain–Stefanov–Uhlmann 2007):**
with ZERO curvature or smallness restriction, on ANY conformal surface `(Q_L, e^{2μ} I₂)` with
ANY `C²` magnetic intensity `λ : ℝ² → ℝ` and ANY `C³` Pestov-admissible function `u`:
`‖X_λ (V u)‖_μ² + ‖X_λ u‖_μ² - ⟪K_mag (V u), V u⟫_μ = ‖V (X_λ u)‖_μ²`! -/
theorem magnetic_pestov_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u) :
    smNormSq L μ (magVfX μ lam (vfV u)) + smNormSq L μ (magVfX μ lam u) -
        smWeightedSq L μ (magCurv2D μ lam) (vfV u) =
      smNormSq L μ (vfV (magVfX μ lam u)) := by
  have hpestov := pestov_identity_2D L hμ hu hadm
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hlam1 : ContDiff ℝ 1 lam := hlam.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hLc2 : ContDiff ℝ 2 (fun z : R3 => lam (xy2 z)) := hlam.comp (contDiff_xy2.of_le le_top)
  have hLc1 : ContDiff ℝ 1 (fun z : R3 => lam (xy2 z)) := hLc2.of_le (by norm_num)
  have hVu2 : ContDiff ℝ 2 (vfV u) := contDiff_dR_mag (n := 2) hu 2
  have hVu1 : ContDiff ℝ 1 (vfV u) := hVu2.of_le (by norm_num)
  have hVVu1 : ContDiff ℝ 1 (vfV (vfV u)) := contDiff_dR_mag (n := 1) hVu2 2
  have hXu2 : ContDiff ℝ 2 (vfX μ u) := contDiff_vfX_mag (n := 2) hμ hu
  have hXpu2 : ContDiff ℝ 2 (vfXperp μ u) := contDiff_vfXperp_mag (n := 2) hμ hu
  have hXVu1 : ContDiff ℝ 1 (vfX μ (vfV u)) := contDiff_vfX_mag (n := 1) hμ2 hVu2
  have hVXu1 : ContDiff ℝ 1 (vfV (vfX μ u)) := contDiff_dR_mag (n := 1) hXu2 2
  -- Step 1: `V (X_λ u) = V (X u) + λ V² u`:
  have hVXlam : vfV (magVfX μ lam u) = fun p => vfV (vfX μ u) p + lam (xy2 p) * vfV (vfV u) p :=
    funext fun p => by
      change dR 2 (fun z => vfX μ u z + lam (xy2 z) * vfV u z) p = _
      rw [dR_add_mag (hXu2.differentiable (by simp) p)
        ((hLc1.differentiable (by simp) p).fun_mul (hVu1.differentiable (by simp) p)) 2,
        dR_mul_mag (hLc1.differentiable (by simp) p) (hVu1.differentiable (by simp) p) 2,
        dR_comp_xy2_2 hlam1 p, zero_mul, zero_add]
      rfl
  -- Expand all three `smNormSq` terms:
  have h1 : smNormSq L μ (magVfX μ lam (vfV u)) =
      smNormSq L μ (vfX μ (vfV u)) +
        2 * smInner L μ (vfX μ (vfV u)) (fun p => lam (xy2 p) * vfV (vfV u) p) +
        smNormSq L μ (fun p => lam (xy2 p) * vfV (vfV u) p) :=
    smNormSq_add_mag hμ.continuous hXVu1.continuous (hLc1.continuous.mul hVVu1.continuous)
  have h2 : smNormSq L μ (magVfX μ lam u) =
      smNormSq L μ (vfX μ u) +
        2 * smInner L μ (vfX μ u) (fun p => lam (xy2 p) * vfV u p) +
        smNormSq L μ (fun p => lam (xy2 p) * vfV u p) :=
    smNormSq_add_mag hμ.continuous hXu2.continuous (hLc1.continuous.mul hVu1.continuous)
  have h3 : smNormSq L μ (vfV (magVfX μ lam u)) =
      smNormSq L μ (vfV (vfX μ u)) +
        2 * smInner L μ (vfV (vfX μ u)) (fun p => lam (xy2 p) * vfV (vfV u) p) +
        smNormSq L μ (fun p => lam (xy2 p) * vfV (vfV u) p) := by
    rw [hVXlam]
    exact smNormSq_add_mag hμ.continuous hVXu1.continuous (hLc1.continuous.mul hVVu1.continuous)
  -- Step 2: Periodicity and boundary vanishing of `V u` and `X_⊥ u`:
  have hu_per := hadm.1
  have hVu_per : ∀ x y θ, vfV u (mk3 x y (θ + 2 * Real.pi)) = vfV u (mk3 x y θ) := by
    intro x y θ
    have hshift : (fun s => u (mk3 x y (s + 2 * Real.pi))) = fun s => u (mk3 x y s) :=
      funext fun s => hu_per x y s
    have h1d : HasDerivAt (fun s => u (mk3 x y s)) (vfV u (mk3 x y θ)) θ := by
      have hm : HasDerivAt (fun s => mk3 x y s) (b3 2) θ := by
        have heq : (fun s => mk3 x y s) = fun s => x • b3 0 + y • b3 1 + s • b3 2 :=
          funext fun s => mk3_eq_lin' x y s
        rw [heq]; simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add (x • b3 0 + y • b3 1)
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hm
    have h2d : HasDerivAt (fun s => u (mk3 x y (s + 2 * Real.pi)))
        (vfV u (mk3 x y (θ + 2 * Real.pi))) θ := by
      have hm : HasDerivAt (fun s => mk3 x y (s + 2 * Real.pi)) (b3 2) θ := by
        have heq : (fun s => mk3 x y (s + 2 * Real.pi)) =
            fun s => x • b3 0 + y • b3 1 + (s + 2 * Real.pi) • b3 2 :=
          funext fun s => mk3_eq_lin' x y (s + 2 * Real.pi)
        rw [heq]
        simpa using (((hasDerivAt_id θ).add_const (2 * Real.pi)).smul_const (b3 2)).const_add
          (x • b3 0 + y • b3 1)
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hm
    rw [hshift] at h2d
    exact h2d.unique h1d
  have hXpu_per : ∀ x y θ, vfXperp μ u (mk3 x y (θ + 2 * Real.pi)) = vfXperp μ u (mk3 x y θ) := by
    intro x y θ
    have hd_per : ∀ j : Fin 3, dR j u (mk3 x y (θ + 2 * Real.pi)) = dR j u (mk3 x y θ) := by
      intro j
      have hsh : (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) = u := funext fun p => by
        have hmk : p + (2 * Real.pi) • b3 2 = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
          ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        have hp : p = mk3 (p 0) (p 1) (p 2) := by ext k; fin_cases k <;> rfl
        rw [hmk, hu_per, ← hp]
      have hfd : fderiv ℝ (fun p : R3 => u (p + (2 * Real.pi) • b3 2)) (mk3 x y θ) =
          fderiv ℝ u (mk3 x y (θ + 2 * Real.pi)) := by
        have hadd : HasFDerivAt (fun p : R3 => p + (2 * Real.pi) • b3 2)
            (ContinuousLinearMap.id ℝ R3) (mk3 x y θ) :=
          (hasFDerivAt_id _).add_const _
        have hmk : mk3 x y θ + (2 * Real.pi) • b3 2 = mk3 x y (θ + 2 * Real.pi) := by
          ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        have hfd_u : HasFDerivAt u (fderiv ℝ u (mk3 x y (θ + 2 * Real.pi)))
            (mk3 x y θ + (2 * Real.pi) • b3 2) := by
          rw [hmk]; exact (hu.differentiable (by simp) _).hasFDerivAt
        have hc := (hfd_u.comp (mk3 x y θ) hadd).fderiv
        simpa [Function.comp_def] using hc
      rw [hsh] at hfd
      exact congrArg (fun L : R3 →L[ℝ] ℝ => L (b3 j)) hfd.symm
    unfold vfXperp
    have hxy : xy2 (mk3 x y (θ + 2 * Real.pi)) = xy2 (mk3 x y θ) := by ext k; fin_cases k <;> rfl
    have h2 : mk3 x y (θ + 2 * Real.pi) 2 = θ + 2 * Real.pi := rfl
    have h2' : mk3 x y θ 2 = θ := rfl
    rw [hxy, h2, h2', Real.cos_add_two_pi, Real.sin_add_two_pi, hd_per 0, hd_per 1, hd_per 2]
  have hVu_bdx : ∀ y θ, vfV u (mk3 (L / 2) y θ) = 0 ∧ vfV u (mk3 (-L / 2) y θ) = 0 := by
    intro y θ
    refine ⟨?_, ?_⟩
    · have h1d : HasDerivAt (fun s => u (mk3 (L / 2) y s)) (vfV u (mk3 (L / 2) y θ)) θ := by
        have hm : HasDerivAt (fun s => mk3 (L / 2) y s) (b3 2) θ := by
          have heq : (fun s => mk3 (L / 2) y s) = fun s => (L / 2) • b3 0 + y • b3 1 + s • b3 2 :=
            funext fun s => mk3_eq_lin' (L / 2) y s
          rw [heq]
          simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add ((L / 2) • b3 0 + y • b3 1)
        exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hm
      have h0 : (fun s => u (mk3 (L / 2) y s)) = fun _ => 0 := funext fun s => (hadm.2.1 y s).1
      rw [h0] at h1d; exact h1d.unique (hasDerivAt_const θ 0)
    · have h1d : HasDerivAt (fun s => u (mk3 (-L / 2) y s)) (vfV u (mk3 (-L / 2) y θ)) θ := by
        have hm : HasDerivAt (fun s => mk3 (-L / 2) y s) (b3 2) θ := by
          have heq : (fun s => mk3 (-L / 2) y s) = fun s => (-L / 2) • b3 0 + y • b3 1 + s • b3 2 :=
            funext fun s => mk3_eq_lin' (-L / 2) y s
          rw [heq]
          simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add ((-L / 2) • b3 0 + y • b3 1)
        exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hm
      have h0 : (fun s => u (mk3 (-L / 2) y s)) = fun _ => 0 := funext fun s => (hadm.2.1 y s).2
      rw [h0] at h1d; exact h1d.unique (hasDerivAt_const θ 0)
  have hVu_bdy : ∀ x θ, vfV u (mk3 x (L / 2) θ) = 0 ∧ vfV u (mk3 x (-L / 2) θ) = 0 := by
    intro x θ
    refine ⟨?_, ?_⟩
    · have h1d : HasDerivAt (fun s => u (mk3 x (L / 2) s)) (vfV u (mk3 x (L / 2) θ)) θ := by
        have hm : HasDerivAt (fun s => mk3 x (L / 2) s) (b3 2) θ := by
          have heq : (fun s => mk3 x (L / 2) s) = fun s => x • b3 0 + (L / 2) • b3 1 + s • b3 2 :=
            funext fun s => mk3_eq_lin' x (L / 2) s
          rw [heq]
          simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add (x • b3 0 + (L / 2) • b3 1)
        exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hm
      have h0 : (fun s => u (mk3 x (L / 2) s)) = fun _ => 0 := funext fun s => (hadm.2.2 x s).1
      rw [h0] at h1d; exact h1d.unique (hasDerivAt_const θ 0)
    · have h1d : HasDerivAt (fun s => u (mk3 x (-L / 2) s)) (vfV u (mk3 x (-L / 2) θ)) θ := by
        have hm : HasDerivAt (fun s => mk3 x (-L / 2) s) (b3 2) θ := by
          have heq : (fun s => mk3 x (-L / 2) s) = fun s => x • b3 0 + (-L / 2) • b3 1 + s • b3 2 :=
            funext fun s => mk3_eq_lin' x (-L / 2) s
          rw [heq]
          simpa using ((hasDerivAt_id θ).smul_const (b3 2)).const_add (x • b3 0 + (-L / 2) • b3 1)
        exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hm
      have h0 : (fun s => u (mk3 x (-L / 2) s)) = fun _ => 0 := funext fun s => (hadm.2.2 x s).2
      rw [h0] at h1d; exact h1d.unique (hasDerivAt_const θ 0)
  -- Step 3: Exact cross-term identity via `[V, X] = X_⊥`, `V`-IBP, `[V, X_⊥] = -X`, and `X_⊥`-IBP!
  have hcomm_diff : smInner L μ (vfX μ (vfV u)) (fun p => lam (xy2 p) * vfV (vfV u) p) -
      smInner L μ (vfV (vfX μ u)) (fun p => lam (xy2 p) * vfV (vfV u) p) =
      -smInner L μ (fun p => lam (xy2 p) * vfXperp μ u p) (vfV (vfV u)) := by
    have heq : vfV (vfX μ u) = fun p => vfX μ (vfV u) p + vfXperp μ u p :=
      funext fun p => by linarith [isothermal_comm_VX hμ2 hu2 p]
    have hLVVu_c : Continuous (fun p => lam (xy2 p) * vfV (vfV u) p) :=
      hLc1.continuous.mul hVVu1.continuous
    rw [heq, smInner_add_left_mag hμ.continuous hXVu1.continuous hXpu2.continuous hLVVu_c]
    have hrearr : smInner L μ (vfXperp μ u) (fun p => lam (xy2 p) * vfV (vfV u) p) =
        smInner L μ (fun p => lam (xy2 p) * vfXperp μ u p) (vfV (vfV u)) := by
      unfold smInner
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by ring
    linarith
  have hVibp : smInner L μ (fun p => lam (xy2 p) * vfXperp μ u p) (vfV (vfV u)) =
      -smInner L μ (fun p => lam (xy2 p) * vfV (vfXperp μ u) p) (vfV u) := by
    have hsk := smInner_V_skew L hμ1 (hLc1.mul (hXpu2.of_le (by norm_num))) hVu1
      (fun x y θ => by simp [xy2, hXpu_per]) hVu_per
    have hVprod : vfV (fun p => lam (xy2 p) * vfXperp μ u p) =
        fun p => lam (xy2 p) * vfV (vfXperp μ u) p := funext fun p => by
      unfold vfV
      rw [dR_mul_mag (hLc1.differentiable (by simp) p) (hXpu2.differentiable (by simp) p) 2,
        dR_comp_xy2_2 hlam1 p, zero_mul, zero_add]
    rw [hVprod] at hsk
    linarith [hsk]
  have hVXperp_sub : smInner L μ (fun p => lam (xy2 p) * vfV (vfXperp μ u) p) (vfV u) =
      smInner L μ (vfXperp μ (vfV u)) (fun p => lam (xy2 p) * vfV u p) -
        smInner L μ (vfX μ u) (fun p => lam (xy2 p) * vfV u p) := by
    have hsp : (fun p => lam (xy2 p) * vfV (vfXperp μ u) p) =
        fun p => lam (xy2 p) * vfXperp μ (vfV u) p + (-(lam (xy2 p) * vfX μ u p)) :=
      funext fun p => by
        have h := isothermal_comm_VXperp hμ2 hu2 p
        linear_combination lam (xy2 p) * h
    have hc1 : Continuous (fun p => lam (xy2 p) * vfXperp μ (vfV u) p) :=
      hLc1.continuous.mul (contDiff_vfXperp_mag (n := 0) hμ1 hVu1).continuous
    have hc2 : Continuous (fun p => -(lam (xy2 p) * vfX μ u p)) :=
      (hLc1.continuous.mul hXu2.continuous).neg
    rw [hsp, smInner_add_left_mag hμ.continuous hc1 hc2 hVu1.continuous, smInner_neg_left_mag]
    have ha : smInner L μ (fun p => lam (xy2 p) * vfXperp μ (vfV u) p) (vfV u) =
        smInner L μ (vfXperp μ (vfV u)) (fun p => lam (xy2 p) * vfV u p) := by
      unfold smInner
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by ring
    have hb : smInner L μ (fun p => lam (xy2 p) * vfX μ u p) (vfV u) =
        smInner L μ (vfX μ u) (fun p => lam (xy2 p) * vfV u p) := by
      unfold smInner
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by ring
    linarith
  have hXp_ibp : 2 * smInner L μ (vfXperp μ (vfV u)) (fun p => lam (xy2 p) * vfV u p) =
      -smWeightedSq L μ (vfXperp μ (fun z => lam (xy2 z))) (vfV u) := by
    have hsk := smInner_Xperp_skew L hμ2 hVu1 (hLc1.mul hVu1)
      (fun x y θ => by simp [xy2, hVu_per])
      (fun y θ => ⟨by simp [(hVu_bdx y θ).1], by simp [(hVu_bdx y θ).2]⟩)
      (fun x θ => ⟨by simp [(hVu_bdy x θ).1], by simp [(hVu_bdy x θ).2]⟩)
    have hprod : vfXperp μ (fun p => lam (xy2 p) * vfV u p) =
        fun p => vfXperp μ (fun z => lam (xy2 z)) p * vfV u p +
          lam (xy2 p) * vfXperp μ (vfV u) p := funext fun p => by
      unfold vfXperp
      rw [dR_mul_mag (hLc1.differentiable (by simp) p) (hVu1.differentiable (by simp) p) 0,
        dR_mul_mag (hLc1.differentiable (by simp) p) (hVu1.differentiable (by simp) p) 1,
        dR_mul_mag (hLc1.differentiable (by simp) p) (hVu1.differentiable (by simp) p) 2,
        dR_comp_xy2_2 hlam1 p]
      ring
    have hc1 : Continuous (fun p => vfXperp μ (fun z => lam (xy2 z)) p * vfV u p) :=
      (contDiff_vfXperp_mag (n := 0) hμ1 hLc1).continuous.mul hVu1.continuous
    have hc2 : Continuous (fun p => lam (xy2 p) * vfXperp μ (vfV u) p) :=
      hLc1.continuous.mul (contDiff_vfXperp_mag (n := 0) hμ1 hVu1).continuous
    rw [hprod, smInner_add_right_mag hμ.continuous hVu1.continuous hc1 hc2] at hsk
    have hs1 : smInner L μ (vfV u) (fun p => lam (xy2 p) * vfXperp μ (vfV u) p) =
        smInner L μ (vfXperp μ (vfV u)) (fun p => lam (xy2 p) * vfV u p) := by
      unfold smInner
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by ring
    have hs2 : smInner L μ (vfV u) (fun p => vfXperp μ (fun z => lam (xy2 z)) p * vfV u p) =
        smWeightedSq L μ (vfXperp μ (fun z => lam (xy2 z))) (vfV u) := by
      rw [smInner_symm_mag]; rfl
    linarith
  -- Step 4: Decompose `smWeightedSq L μ (magCurv2D μ lam) (vfV u)`:
  have hKmag_split : smWeightedSq L μ (magCurv2D μ lam) (vfV u) =
      smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) -
        smWeightedSq L μ (vfXperp μ (fun z => lam (xy2 z))) (vfV u) +
        smNormSq L μ (fun p => lam (xy2 p) * vfV u p) := by
    have hKc : Continuous (fun p : R3 => gaussCurv2D μ (xy2 p) * vfV u p) := by
      have hμ00 : ContDiff ℝ 1 (d2 0 (d2 0 μ)) := contDiff_d2_mag (contDiff_d2_mag hμ 0) 0
      have hμ11 : ContDiff ℝ 1 (d2 1 (d2 1 μ)) := contDiff_d2_mag (contDiff_d2_mag hμ 1) 1
      have hk1 : ContDiff ℝ 1 (gaussCurv2D μ) :=
        ((contDiff_const.mul (hμ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).exp.neg).mul
          (hμ00.add hμ11)
      exact (hk1.continuous.comp contDiff_xy2.continuous).mul hVu1.continuous
    have hXlc : Continuous (fun p : R3 => vfXperp μ (fun z => lam (xy2 z)) p * vfV u p) :=
      (contDiff_vfXperp_mag (n := 0) hμ1 hLc1).continuous.mul hVu1.continuous
    have hL2c : Continuous (fun p : R3 => (lam (xy2 p)) ^ 2 * vfV u p) :=
      (hLc1.continuous.pow 2).mul hVu1.continuous
    have hrew : (fun p : R3 => magCurv2D μ lam p * vfV u p) =
        fun p => (gaussCurv2D μ (xy2 p) * vfV u p +
          (-(vfXperp μ (fun z => lam (xy2 z)) p * vfV u p))) +
          (lam (xy2 p)) ^ 2 * vfV u p := funext fun p => by unfold magCurv2D; ring
    have hsq : smInner L μ (fun p => (lam (xy2 p)) ^ 2 * vfV u p) (vfV u) =
        smNormSq L μ (fun p => lam (xy2 p) * vfV u p) := by
      unfold smNormSq smInner
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by ring
    have hXlc_neg : Continuous (fun p => -(vfXperp μ (fun z => lam (xy2 z)) p * vfV u p)) :=
      hXlc.neg
    have hKsub_c : Continuous (fun p => gaussCurv2D μ (xy2 p) * vfV u p +
        -(vfXperp μ (fun z => lam (xy2 z)) p * vfV u p)) := hKc.add hXlc_neg
    unfold smWeightedSq
    rw [hrew, smInner_add_left_mag hμ.continuous hKsub_c hL2c hVu1.continuous,
      smInner_add_left_mag hμ.continuous hKc hXlc_neg hVu1.continuous,
      smInner_neg_left_mag, hsq]
    ring
  linarith

/-- **EXACT Magnetic X-Ray `(f, α)` Energy Identity (Zero Curvature Restriction!):**
For ANY `C³` `μ`, `C²` magnetic intensity `λ`, `C³` Pestov-admissible `u`, `C¹` scalar `f`, `C²`
1-form `(α₀, α₁)`, and `C¹` `2π`-periodic residual `r` solving
`X_λ u = -(f ∘ xy2 + oneFormEval μ α₀ α₁) + r`:
`‖X_λ (V u)‖_μ² + ‖f - r‖_μ² - ⟪K_mag (V u), V u⟫_μ = ‖V r‖_μ²`! -/
theorem magnetic_xray_exact_energy_identity_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    {f : R2 → ℝ} (hf : ContDiff ℝ 1 f)
    {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (hr_per : ∀ x y θ, r (mk3 x y (θ + 2 * Real.pi)) = r (mk3 x y θ))
    (htrans : ∀ p : R3, magVfX μ lam u p = -(f (xy2 p) + oneFormEval μ α₀ α₁ p) + r p) :
    smNormSq L μ (magVfX μ lam (vfV u)) + smNormSq L μ (fun p => f (xy2 p) - r p) -
        smWeightedSq L μ (magCurv2D μ lam) (vfV u) =
      smNormSq L μ (vfV r) := by
  have hpestov := magnetic_pestov_identity_2D L hμ hlam hu hadm
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  let a1 : R3 → ℝ := fun p => -oneFormEval μ α₀ α₁ p
  let g0 : R3 → ℝ := fun p => r p - f (xy2 p)
  have ha1_c2 : ContDiff ℝ 2 a1 := by
    have hE : ContDiff ℝ 2 (fun z : R3 => Real.exp (-μ (xy2 z))) :=
      ((hμ2.comp (contDiff_xy2.of_le le_top)).neg).exp
    have hc : ContDiff ℝ 2 (fun z : R3 => Real.cos (z 2)) :=
      (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
    have hs : ContDiff ℝ 2 (fun z : R3 => Real.sin (z 2)) :=
      (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
    exact (hE.mul (((hα₀.comp (contDiff_xy2.of_le le_top)).mul hc).add
      ((hα₁.comp (contDiff_xy2.of_le le_top)).mul hs))).neg
  have hg0_c1 : ContDiff ℝ 1 g0 := hr.sub (hf.comp (contDiff_xy2.of_le le_top))
  have hVa1_c1 : ContDiff ℝ 1 (vfV a1) := contDiff_dR_mag (n := 1) ha1_c2 2
  have hVg0_c : Continuous (vfV g0) := (contDiff_dR_mag (n := 0) hg0_c1 2).continuous
  have hVr_c : Continuous (vfV r) := (contDiff_dR_mag (n := 0) hr 2).continuous
  have ha1_per : ∀ x y θ, a1 (mk3 x y (θ + 2 * Real.pi)) = a1 (mk3 x y θ) := fun x y θ => by
    simp [a1, oneFormEval, xy2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hg0_per : ∀ x y θ, g0 (mk3 x y (θ + 2 * Real.pi)) = g0 (mk3 x y θ) := fun x y θ => by
    simp [g0, xy2, hr_per]
  -- Explicit angular derivative `V a1` and `V² a1 = -a1`:
  have hcos_d : ∀ p : R3, dR 2 (fun z : R3 => Real.cos (z 2)) p = -Real.sin (p 2) := fun p => by
    unfold dR
    have hp := (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt (x := p)
    have h := ((Real.hasDerivAt_cos (p 2)).hasFDerivAt.comp p hp).fderiv
    rw [show (fun z : R3 => Real.cos (z 2)) =
      Real.cos ∘ (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ)
      from rfl, h]
    simp [b3, EuclideanSpace.basisFun_apply]
  have hsin_d : ∀ p : R3, dR 2 (fun z : R3 => Real.sin (z 2)) p = Real.cos (p 2) := fun p => by
    unfold dR
    have hp := (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt (x := p)
    have h := ((Real.hasDerivAt_sin (p 2)).hasFDerivAt.comp p hp).fderiv
    rw [show (fun z : R3 => Real.sin (z 2)) =
      Real.sin ∘ (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ)
      from rfl, h]
    simp [b3, EuclideanSpace.basisFun_apply]
  have hV_oneForm : ∀ {β₀ β₁ : R2 → ℝ}, ContDiff ℝ 1 β₀ → ContDiff ℝ 1 β₁ → ∀ p : R3,
      vfV (oneFormEval μ β₀ β₁) p = oneFormEval μ β₁ (fun q => -β₀ q) p := by
    intro β₀ β₁ hβ₀ hβ₁ p
    have hE0 : dR 2 (fun z : R3 => Real.exp (-μ (xy2 z))) p = 0 :=
      dR_comp_xy2_2 (f := fun q => Real.exp (-μ q)) ((hμ1.neg).exp) p
    have hb00 : dR 2 (fun z : R3 => β₀ (xy2 z)) p = 0 := dR_comp_xy2_2 hβ₀ p
    have hb10 : dR 2 (fun z : R3 => β₁ (xy2 z)) p = 0 := dR_comp_xy2_2 hβ₁ p
    have hEd : DifferentiableAt ℝ (fun z : R3 => Real.exp (-μ (xy2 z))) p :=
      (((hμ1.neg).exp).comp (contDiff_xy2.of_le le_top)).differentiable (by simp) p
    have hb0d : DifferentiableAt ℝ (fun z : R3 => β₀ (xy2 z)) p :=
      (hβ₀.comp (contDiff_xy2.of_le le_top)).differentiable (by simp) p
    have hb1d : DifferentiableAt ℝ (fun z : R3 => β₁ (xy2 z)) p :=
      (hβ₁.comp (contDiff_xy2.of_le le_top)).differentiable (by simp) p
    have hcd : DifferentiableAt ℝ (fun z : R3 => Real.cos (z 2)) p :=
      (Real.contDiff_cos.comp
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).differentiable
        (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) p
    have hsd : DifferentiableAt ℝ (fun z : R3 => Real.sin (z 2)) p :=
      (Real.contDiff_sin.comp
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).differentiable
        (by norm_num : (⊤ : WithTop ℕ∞) ≠ 0) p
    unfold vfV oneFormEval
    rw [dR_mul_mag hEd ((hb0d.fun_mul hcd).fun_add (hb1d.fun_mul hsd)) 2, hE0, zero_mul, zero_add,
      dR_add_mag (hb0d.fun_mul hcd) (hb1d.fun_mul hsd) 2,
      dR_mul_mag hb0d hcd 2, dR_mul_mag hb1d hsd 2, hb00, hb10, hcos_d, hsin_d]
    ring
  have hVa1_eq : vfV a1 = fun p => -oneFormEval μ α₁ (fun q => -α₀ q) p := funext fun p => by
    unfold a1
    change dR 2 (fun z => -oneFormEval μ α₀ α₁ z) p = _
    rw [dR_neg_mag]
    exact congrArg Neg.neg (hV_oneForm (hα₀.of_le (by norm_num)) (hα₁.of_le (by norm_num)) p)
  have hVa1_per : ∀ x y θ, vfV a1 (mk3 x y (θ + 2 * Real.pi)) = vfV a1 (mk3 x y θ) :=
    fun x y θ => by
    rw [hVa1_eq]
    simp [oneFormEval, xy2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hVVa1 : vfV (vfV a1) = fun p => -a1 p := funext fun p => by
    rw [hVa1_eq]
    unfold a1
    change dR 2 (fun z => -oneFormEval μ α₁ (fun q => -α₀ q) z) p = _
    rw [dR_neg_mag]
    have hv := hV_oneForm (hα₁.of_le (by norm_num)) (hα₀.of_le (by norm_num)).neg p
    change -vfV (oneFormEval μ α₁ (fun q => -α₀ q)) p = _
    rw [hv]; unfold oneFormEval; ring
  have hVg0 : vfV g0 = vfV r := funext fun p => by
    unfold g0 vfV
    have hfd : DifferentiableAt ℝ (fun z => f (xy2 z)) p :=
      (hf.comp (contDiff_xy2.of_le le_top)).differentiable (by simp) p
    have h1 : (fun z => r z - f (xy2 z)) = fun z => r z + (-(f (xy2 z))) := funext fun z => by ring
    rw [h1, dR_add_mag (hr.differentiable (by simp) p) hfd.fun_neg 2, dR_neg_mag,
      dR_comp_xy2_2 hf p, neg_zero, add_zero]
  have hXu_eq : magVfX μ lam u = fun p => a1 p + g0 p := funext fun p => by
    rw [htrans p]; dsimp only [a1, g0]; ring
  have hVXu_eq : vfV (magVfX μ lam u) = fun p => vfV a1 p + vfV r p := funext fun p => by
    rw [hXu_eq]
    unfold vfV
    rw [dR_add_mag (ha1_c2.differentiable (by simp) p) (hg0_c1.differentiable (by simp) p) 2]
    exact congrArg (vfV a1 p + ·) (congrFun hVg0 p)
  have hVa1_norm : smNormSq L μ (vfV a1) = smNormSq L μ a1 := by
    unfold smNormSq
    have hsk := smInner_V_skew L hμ1 hVa1_c1 (ha1_c2.of_le (by norm_num)) hVa1_per ha1_per
    rw [hVVa1, smInner_neg_left_mag] at hsk
    linarith
  have hVa1_r : smInner L μ (vfV a1) (vfV r) = smInner L μ a1 g0 := by
    have hsk := smInner_V_skew L hμ1 hVa1_c1 hg0_c1 hVa1_per hg0_per
    rw [hVVa1, hVg0, smInner_neg_left_mag] at hsk
    linarith
  have hg0_norm : smNormSq L μ g0 = smNormSq L μ (fun p => f (xy2 p) - r p) := by
    unfold smNormSq smInner
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by dsimp only [g0]; ring
  have hnorm_X : smNormSq L μ (magVfX μ lam u) =
      smNormSq L μ a1 + 2 * smInner L μ a1 g0 + smNormSq L μ g0 := by
    rw [hXu_eq]; exact smNormSq_add_mag hμ.continuous ha1_c2.continuous hg0_c1.continuous
  have hnorm_VX : smNormSq L μ (vfV (magVfX μ lam u)) =
      smNormSq L μ (vfV a1) + 2 * smInner L μ (vfV a1) (vfV r) + smNormSq L μ (vfV r) := by
    rw [hVXu_eq]; exact smNormSq_add_mag hμ.continuous hVa1_c1.continuous hVr_c
  linarith

/-- **Explicit Curved 2D Magnetic X-Ray Stability under `K_mag ≤ κ` (`κ * C_P < 1`, covering BOTH
non-positive magnetic curvature `κ = 0` AND flat/mildly curved space with `λ ≠ 0`!):**
`(1 - κ C_P) ‖X_λ V u‖_μ² + ‖f - r‖_μ² ≤ ‖V r‖_μ²` and explicit `L²(Q_L, g_μ)` stability for `f`:
`√(∫_{Q_L} f² e^{2μ}) ≤ (1 / √π) √(‖r‖_μ² + ‖V r‖_μ²)`. -/
theorem magnetic_xray_stability_2D {L κ C_P : ℝ} (hL : 0 < L) (_hCP : 0 ≤ C_P) (hκ : 0 ≤ κ)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ C_P * smNormSq L μ (magVfX μ lam (vfV u)))
    {f : R2 → ℝ} (hf : ContDiff ℝ 1 f)
    {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (hr_per : ∀ x y θ, r (mk3 x y (θ + 2 * Real.pi)) = r (mk3 x y θ))
    (htrans : ∀ p : R3, magVfX μ lam u p = -(f (xy2 p) + oneFormEval μ α₀ α₁ p) + r p) :
    (1 - κ * C_P) * smNormSq L μ (magVfX μ lam (vfV u)) +
        smNormSq L μ (fun p => f (xy2 p) - r p) ≤
      smNormSq L μ (vfV r) ∧
    (κ * C_P ≤ 1 →
      Real.sqrt (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y))) ≤
        (1 / Real.sqrt Real.pi) * Real.sqrt (smNormSq L μ r + smNormSq L μ (vfV r))) := by
  have hid := magnetic_xray_exact_energy_identity_2D L hμ hlam hu hadm hf hα₀ hα₁ hr hr_per htrans
  have hKbd := smWeightedSq_le_of_bound hL hμ.continuous (contDiff_magCurv2D hμ hlam)
    (contDiff_dR_mag (n := 2) hu 2).continuous hK
  have hKpoin : smWeightedSq L μ (magCurv2D μ lam) (vfV u) ≤
      κ * C_P * smNormSq L μ (magVfX μ lam (vfV u)) := by
    calc smWeightedSq L μ (magCurv2D μ lam) (vfV u)
        ≤ κ * smNormSq L μ (vfV u) := hKbd
      _ ≤ κ * (C_P * smNormSq L μ (magVfX μ lam (vfV u))) := mul_le_mul_of_nonneg_left hpoinV hκ
      _ = κ * C_P * smNormSq L μ (magVfX μ lam (vfV u)) := by ring
  have hmain : (1 - κ * C_P) * smNormSq L μ (magVfX μ lam (vfV u)) +
      smNormSq L μ (fun p => f (xy2 p) - r p) ≤ smNormSq L μ (vfV r) := by linarith
  refine ⟨hmain, fun hκCP => ?_⟩
  have hXVu_nn : 0 ≤ smNormSq L μ (magVfX μ lam (vfV u)) := smNormSq_nonneg_mag hL μ _
  have hfr_le : smNormSq L μ (fun p => f (xy2 p) - r p) ≤ smNormSq L μ (vfV r) := by
    nlinarith
  -- Pointwise `f² ≤ 2 (f - r)² + 2 r²`, then integrate over `Q_L × [-π, π]`:
  have hf_sm_le : smNormSq L μ (fun p => f (xy2 p)) ≤
      2 * smNormSq L μ (fun p => f (xy2 p) - r p) + 2 * smNormSq L μ r := by
    have hdiff : smNormSq L μ (fun p => 2 * (f (xy2 p) - r p) ^ 2 + 2 * r p ^ 2 - f (xy2 p) ^ 2) =
        smNormSq L μ (fun p => 2 * (f (xy2 p) - r p) ^ 2 + 2 * r p ^ 2 - f (xy2 p) ^ 2) := rfl
    have hcs : smNormSq L μ (fun p => f (xy2 p)) =
        smNormSq L μ (fun p => (f (xy2 p) - r p) + r p) := by
      congr 1; funext p; ring
    have hfr_c : Continuous (fun p => f (xy2 p) - r p) :=
      (hf.continuous.comp contDiff_xy2.continuous).sub hr.continuous
    have hrn_c : Continuous (fun p => -r p) := hr.continuous.neg
    rw [hcs, smNormSq_add_mag hμ.continuous hfr_c hr.continuous]
    have hnn : 0 ≤ smNormSq L μ (fun p => (f (xy2 p) - r p) + (-r p)) :=
      smNormSq_nonneg_mag hL μ _
    rw [smNormSq_add_mag hμ.continuous hfr_c hrn_c] at hnn
    have hneg_r : smNormSq L μ (fun p => -r p) = smNormSq L μ r := by
      unfold smNormSq smInner
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun θ _ => by ring
    have hneg_in : smInner L μ (fun p => f (xy2 p) - r p) (fun p => -r p) =
        -smInner L μ (fun p => f (xy2 p) - r p) r := by
      rw [smInner_symm_mag, smInner_neg_left_mag, smInner_symm_mag]
    linarith
  have h2pi : smNormSq L μ (fun p => f (xy2 p)) =
      (2 * Real.pi) * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := by
    unfold smNormSq smInner
    have hθ : ∀ x y : ℝ, (∫ _θ in (-Real.pi)..Real.pi,
        f (xy2 (mk3 x y _θ)) * f (xy2 (mk3 x y _θ)) * Real.exp (2 * μ (mk2 x y))) =
        (2 * Real.pi) * (f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y))) := fun x y => by
      have hxy : ∀ θ, xy2 (mk3 x y θ) = mk2 x y := fun θ => by ext k; fin_cases k <;> rfl
      simp_rw [hxy, intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp_rw [hθ, intervalIntegral.integral_const_mul]
  have hInt_nn : 0 ≤ ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := by
    refine intervalIntegral.integral_nonneg (by linarith) fun x _ =>
      intervalIntegral.integral_nonneg (by linarith) fun y _ =>
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hInt_le : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) ≤
      (1 / Real.pi) * (smNormSq L μ r + smNormSq L μ (vfV r)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hbd : (2 * Real.pi) * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) ≤
        2 * (smNormSq L μ r + smNormSq L μ (vfV r)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hbd (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [mul_div_cancel_left₀ _ (by positivity)] at hdiv
    calc _ ≤ 2 * (smNormSq L μ r + smNormSq L μ (vfV r)) / (2 * Real.pi) := hdiv
      _ = (1 / Real.pi) * (smNormSq L μ r + smNormSq L μ (vfV r)) := by field_simp
  have hsqrt := Real.sqrt_le_sqrt hInt_le
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / Real.pi), Real.sqrt_div (by norm_num),
    Real.sqrt_one] at hsqrt
  exact hsqrt

/-- Helper: vanishing 1D integral of a nonnegative continuous function on `[a, b]` (`a < b`). -/
private lemma eq_zero_on_Icc_of_int_zero {a b : ℝ} (hab : a < b) {h : ℝ → ℝ} (hh : Continuous h)
    (hnn : ∀ t : ℝ, 0 ≤ h t) (h0 : ∫ t in a..b, h t = 0) :
    ∀ t ∈ Set.Icc a b, h t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < h t := lt_of_le_of_ne (hnn t) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hh) t hpos
  set u := max a (t - δ / 2)
  set v := min b (t + δ / 2)
  have huv : u < v := by
    dsimp only [u, v]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht.1, hδ]⟩, ⟨by linarith [ht.2, hδ], by linarith [hδ]⟩⟩
  have h_mid : 0 < ∫ s in u..v, h s := by
    obtain ⟨m, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Set.Icc u v, m ≤ h s := by
      have hne_uv : (Set.Icc u v).Nonempty := ⟨u, le_rfl, huv.le⟩
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_uv hh.continuousOn
      refine ⟨h s₀, hball ?_, fun s hs => hmin hs⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : t - δ / 2 ≤ s₀ := le_trans (le_max_right _ _) hs₀.1
      have h2 : s₀ ≤ t + δ / 2 := le_trans hs₀.2 (min_le_right _ _)
      constructor <;> linarith
    have hle : ∫ _s in u..v, m ≤ ∫ s in u..v, h s :=
      intervalIntegral.integral_mono_on huv.le intervalIntegrable_const (hh.intervalIntegrable _ _)
        hm.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hpm : 0 < (v - u) * m := mul_pos (sub_pos.mpr huv) hm.1
    linarith
  have h1 : 0 ≤ ∫ s in a..u, h s :=
    intervalIntegral.integral_nonneg (le_max_left _ _) fun s _ => hnn s
  have h2 : 0 ≤ ∫ s in v..b, h s :=
    intervalIntegral.integral_nonneg (min_le_left _ _) fun s _ => hnn s
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh.intervalIntegrable a u) (hh.intervalIntegrable u v)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh.intervalIntegrable a v) (hh.intervalIntegrable v b)
  linarith

/-- Helper: vanishing double integral of a nonnegative continuous function on `[-L/2, L/2]²`. -/
private lemma eq_zero_on_sq_of_int_zero {L : ℝ} (hL : 0 < L) {g : R2 → ℝ} (hg : Continuous g)
    (hnn : ∀ q : R2, 0 ≤ g q)
    (h0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), g (mk2 x y) = 0) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), g (mk2 x y) = 0 := by
  have hy_cont : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), g (mk2 x y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun x y => g (mk2 x y)) from hg.comp continuous_mk2_prod')
      (-L / 2) (L / 2)
  have hy_nn : ∀ x : ℝ, 0 ≤ ∫ y in (-L / 2)..(L / 2), g (mk2 x y) := fun x =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ => hnn (mk2 x y)
  have hx0 := eq_zero_on_Icc_of_int_zero (by linarith : -L / 2 < L / 2) hy_cont hy_nn h0
  intro x hx y hy
  have h1c : Continuous (fun t : ℝ => g (mk2 x t)) :=
    hg.comp (continuous_mk2_prod'.comp ((continuous_const (y := x)).prodMk continuous_id))
  exact eq_zero_on_Icc_of_int_zero (by linarith : -L / 2 < L / 2) h1c (fun t => hnn (mk2 x t))
    (hx0 x hx) y hy

/-- **Curved 2D Magnetic X-Ray Solenoidal Injectivity (`I_{g, Ω}(f, α) = 0 ⟹ f = 0 ∧ α = d u₀`):**
holds for ANY `K_mag ≤ κ` with `κ * C_P < 1` (covering BOTH non-positive magnetic curvature `κ = 0`
AND flat/mildly curved domains with nonzero magnetic field `λ ≠ 0`!). -/
theorem magnetic_xray_solenoidal_injective_2D {L κ C_P : ℝ} (hL : 0 < L)
    (hCP : 0 ≤ C_P) (hκ : 0 ≤ κ) (hκCP : κ * C_P < 1)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {lam : R2 → ℝ} (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ C_P * smNormSq L μ (magVfX μ lam (vfV u)))
    {f : R2 → ℝ} (hf : ContDiff ℝ 1 f)
    {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    (htrans : ∀ p : R3, magVfX μ lam u p = -(f (xy2 p) + oneFormEval μ α₀ α₁ p)) :
    let u₀ : R2 → ℝ := fun q => -u (mk3 (q 0) (q 1) 0)
    ContDiff ℝ 3 u₀ ∧
    (∀ y, u₀ (mk2 (L / 2) y) = 0 ∧ u₀ (mk2 (-L / 2) y) = 0) ∧
    (∀ x, u₀ (mk2 x (L / 2)) = 0 ∧ u₀ (mk2 x (-L / 2)) = 0) ∧
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      f (mk2 x y) = 0 ∧ α₀ (mk2 x y) = d2 0 u₀ (mk2 x y) ∧ α₁ (mk2 x y) = d2 1 u₀ (mk2 x y) := by
  intro u₀
  have hst := (magnetic_xray_stability_2D hL hCP hκ hμ hlam hK hu hadm hpoinV hf hα₀ hα₁
    (r := fun _ => (0 : ℝ)) contDiff_const (fun _ _ _ => rfl)
    (fun p => by rw [htrans p, add_zero])).1
  have hVr0 : smNormSq L μ (vfV (fun _ : R3 => (0 : ℝ))) = 0 := by
    unfold smNormSq smInner vfV dR
    have h0 : ∀ p : R3, fderiv ℝ (fun _ : R3 => (0 : ℝ)) p (b3 2) = 0 := fun p => by simp
    simp_rw [h0]; simp
  have hf_norm0 : smNormSq L μ (fun p => f (xy2 p)) = 0 := by
    have heq : (fun p : R3 => f (xy2 p) - (0 : ℝ)) = fun p => f (xy2 p) :=
      funext fun _ => sub_zero _
    rw [heq, hVr0] at hst
    have h1 := smNormSq_nonneg_mag hL μ (magVfX μ lam (vfV u))
    have h2 := smNormSq_nonneg_mag hL μ (fun p => f (xy2 p))
    nlinarith
  have hXVu0 : smNormSq L μ (magVfX μ lam (vfV u)) = 0 := by
    have heq : (fun p : R3 => f (xy2 p) - (0 : ℝ)) = fun p => f (xy2 p) :=
      funext fun _ => sub_zero _
    rw [heq, hVr0, hf_norm0, add_zero] at hst
    have h1 := smNormSq_nonneg_mag hL μ (magVfX μ lam (vfV u))
    nlinarith
  have hVu0_norm : smNormSq L μ (vfV u) = 0 :=
    le_antisymm (by rw [hXVu0, mul_zero] at hpoinV; exact hpoinV) (smNormSq_nonneg_mag hL μ _)
  -- Deduce `f = 0` on `[-L/2, L/2]²`:
  have hf_int0 : ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) = 0 := by
    have h2pi : smNormSq L μ (fun p => f (xy2 p)) =
        (2 * Real.pi) * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
          f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := by
      unfold smNormSq smInner
      have hθ : ∀ x y : ℝ, (∫ _θ in (-Real.pi)..Real.pi,
          f (xy2 (mk3 x y _θ)) * f (xy2 (mk3 x y _θ)) * Real.exp (2 * μ (mk2 x y))) =
          (2 * Real.pi) * (f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y))) := fun x y => by
        have hxy : ∀ θ, xy2 (mk3 x y θ) = mk2 x y := fun θ => by ext k; fin_cases k <;> rfl
        simp_rw [hxy, intervalIntegral.integral_const, smul_eq_mul]; ring
      simp_rw [hθ, intervalIntegral.integral_const_mul]
    rw [h2pi] at hf_norm0
    exact (mul_eq_zero.mp hf_norm0).resolve_left (by positivity)
  have hf_zero : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      f (mk2 x y) = 0 := fun x hx y hy => by
    have hc : Continuous (fun q : R2 => f q ^ 2 * Real.exp (2 * μ q)) :=
      (hf.continuous.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hμ.continuous))
    have h0 := eq_zero_on_sq_of_int_zero hL hc
      (fun q => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hf_int0 x hx y hy
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right (Real.exp_pos _).ne')
  -- Deduce `V u = 0` on `[-L/2, L/2]² × [-π, π]`:
  have hVu_c : Continuous (vfV u) := (contDiff_dR_mag (n := 2) hu 2).continuous
  have hVu_sq_c : Continuous (fun q : R2 => ∫ θ in (-Real.pi)..Real.pi,
      vfV u (mk3 (q 0) (q 1) θ) * vfV u (mk3 (q 0) (q 1) θ) * Real.exp (2 * μ q)) := by
    have h3 : Continuous (fun p : R2 × ℝ =>
        vfV u (mk3 (p.1 0) (p.1 1) p.2) * vfV u (mk3 (p.1 0) (p.1 1) p.2) *
          Real.exp (2 * μ p.1)) := by
      have hm : Continuous (fun p : R2 × ℝ => mk3 (p.1 0) (p.1 1) p.2) :=
        continuous_mk3_prod'.comp
          ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp continuous_fst).prodMk
            ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp
              continuous_fst)).prodMk continuous_snd)
      exact ((hVu_c.comp hm).mul (hVu_c.comp hm)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp continuous_fst)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3
      (-Real.pi) Real.pi
  have hVu_xy0 := eq_zero_on_sq_of_int_zero hL hVu_sq_c
    (fun q => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) hVu0_norm
  have hVu0 : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, vfV u (mk3 x y θ) = 0 := fun x hx y hy θ hθ => by
    have hθ_c : Continuous (fun t =>
        vfV u (mk3 x y t) * vfV u (mk3 x y t) * Real.exp (2 * μ (mk2 x y))) := by
      have hm : Continuous (fun t : ℝ => mk3 x y t) :=
        continuous_mk3_prod'.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
      exact ((hVu_c.comp hm).mul (hVu_c.comp hm)).mul continuous_const
    have h0 := eq_zero_on_Icc_of_int_zero (by linarith [Real.pi_pos] : -Real.pi < Real.pi)
      hθ_c (fun t => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
      (hVu_xy0 x hx y hy) θ hθ
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (Real.exp_pos _).ne')
  -- `u₀ ∈ C³` and vanishes on `∂Q_L`:
  have hlin : ContDiff ℝ 3 (fun q : R2 => mk3 (q 0) (q 1) 0) := by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) 0) =
        fun q => q 0 • b3 0 + q 1 • b3 1 + (0 : ℝ) • b3 2 :=
      funext fun q => mk3_eq_lin' _ _ _
    rw [heq]
    exact ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      contDiff_const).of_le le_top
  refine ⟨(hu.comp hlin).neg,
    fun y => ⟨by simp [u₀, (hadm.2.1 y 0).1], by simp [u₀, (hadm.2.1 y 0).2]⟩,
    fun x => ⟨by simp [u₀, (hadm.2.2 x 0).1], by simp [u₀, (hadm.2.2 x 0).2]⟩, ?_⟩
  intro x hx y hy
  -- Evaluate `magVfX μ lam u = -(f + oneFormEval μ α₀ α₁)` at `θ = 0` and `θ = π/2`!
  -- Show `u(x, y, π/2) = u(x, y, 0)` and `dR j u(x, y, π/2) = dR j u(x, y, 0)` from `V u = 0`:
  have hu_const_θ : ∀ x' ∈ Set.Icc (-L / 2) (L / 2), ∀ y' ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), u (mk3 x' y' θ) = u (mk3 x' y' 0) := by
    intro x' hx' y' hy' θ hθ
    have hftc : ∫ t in (0 : ℝ)..θ, vfV u (mk3 x' y' t) = u (mk3 x' y' θ) - u (mk3 x' y' 0) := by
      have hm_c : Continuous (fun t : ℝ => mk3 x' y' t) :=
        continuous_mk3_prod'.comp ((continuous_const (y := (x', y'))).prodMk continuous_id)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u (mk3 x' y' t))
        (fun t _ => ?_) ((hVu_c.comp hm_c).intervalIntegrable _ _)
      have hm : HasDerivAt (fun s => mk3 x' y' s) (b3 2) t := by
        have heq : (fun s => mk3 x' y' s) = fun s => x' • b3 0 + y' • b3 1 + s • b3 2 :=
          funext fun s => mk3_eq_lin' x' y' s
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (b3 2)).const_add (x' • b3 0 + y' • b3 1)
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hm
    have h0 : ∫ t in (0 : ℝ)..θ, vfV u (mk3 x' y' t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hθ.1] at ht
        exact hVu0 x' hx' y' hy' t
          ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, hθ.2, ht.2]⟩
    linarith
  have hd_u0_0 : d2 0 u₀ (mk2 x y) = -dR 0 u (mk3 x y 0) := by
    have h1 : HasDerivAt (fun s : ℝ => -u (mk3 (x + s) y 0)) (d2 0 u₀ (mk2 x y)) 0 := by
      have hm : HasDerivAt (fun s : ℝ => mk2 x y + s • e2 0) (e2 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add (mk2 x y)
      have hfd : HasFDerivAt u₀ (fderiv ℝ u₀ (mk2 x y)) (mk2 x y + (0 : ℝ) • e2 0) := by
        rw [zero_smul, add_zero]
        exact (((hu.comp hlin).neg).differentiable (by simp) (mk2 x y)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt (0 : ℝ) hm
      have hfun : (fun s : ℝ => u₀ (mk2 x y + s • e2 0)) = fun s : ℝ => -u (mk3 (x + s) y 0) := by
        funext s; simp [u₀, mk2, e2]
      change HasDerivAt (fun s : ℝ => u₀ (mk2 x y + s • e2 0)) _ 0 at hc
      rwa [hfun] at hc
    have h2 : HasDerivAt (fun s : ℝ => -u (mk3 (x + s) y 0)) (-dR 0 u (mk3 x y 0)) 0 := by
      have hm : HasDerivAt (fun s : ℝ => mk3 x y 0 + s • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add (mk3 x y 0)
      have hfd : HasFDerivAt u (fderiv ℝ u (mk3 x y 0)) (mk3 x y 0 + (0 : ℝ) • b3 0) := by
        rw [zero_smul, add_zero]
        exact (hu.differentiable (by simp) (mk3 x y 0)).hasFDerivAt
      have hc := (hfd.comp_hasDerivAt (0 : ℝ) hm).neg
      have hfun : (fun s : ℝ => -u (mk3 x y 0 + s • b3 0)) =
          fun s : ℝ => -u (mk3 (x + s) y 0) := by
        funext s
        have hmk : mk3 x y 0 + s • b3 0 = mk3 (x + s) y 0 := by
          ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [hmk]
      change HasDerivAt (fun s : ℝ => -u (mk3 x y 0 + s • b3 0)) _ 0 at hc
      rwa [hfun] at hc
    exact h1.unique h2
  have hd_u0_1 : d2 1 u₀ (mk2 x y) = -dR 1 u (mk3 x y 0) := by
    have h1 : HasDerivAt (fun s : ℝ => -u (mk3 x (y + s) 0)) (d2 1 u₀ (mk2 x y)) 0 := by
      have hm : HasDerivAt (fun s : ℝ => mk2 x y + s • e2 1) (e2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add (mk2 x y)
      have hfd : HasFDerivAt u₀ (fderiv ℝ u₀ (mk2 x y)) (mk2 x y + (0 : ℝ) • e2 1) := by
        rw [zero_smul, add_zero]
        exact (((hu.comp hlin).neg).differentiable (by simp) (mk2 x y)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt (0 : ℝ) hm
      have hfun : (fun s : ℝ => u₀ (mk2 x y + s • e2 1)) = fun s : ℝ => -u (mk3 x (y + s) 0) := by
        funext s; simp [u₀, mk2, e2]
      change HasDerivAt (fun s : ℝ => u₀ (mk2 x y + s • e2 1)) _ 0 at hc
      rwa [hfun] at hc
    have h2 : HasDerivAt (fun s : ℝ => -u (mk3 x (y + s) 0)) (-dR 1 u (mk3 x y 0)) 0 := by
      have hm : HasDerivAt (fun s : ℝ => mk3 x y 0 + s • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add (mk3 x y 0)
      have hfd : HasFDerivAt u (fderiv ℝ u (mk3 x y 0)) (mk3 x y 0 + (0 : ℝ) • b3 1) := by
        rw [zero_smul, add_zero]
        exact (hu.differentiable (by simp) (mk3 x y 0)).hasFDerivAt
      have hc := (hfd.comp_hasDerivAt (0 : ℝ) hm).neg
      have hfun : (fun s : ℝ => -u (mk3 x y 0 + s • b3 1)) =
          fun s : ℝ => -u (mk3 x (y + s) 0) := by
        funext s
        have hmk : mk3 x y 0 + s • b3 1 = mk3 x (y + s) 0 := by
          ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [hmk]
      change HasDerivAt (fun s : ℝ => -u (mk3 x y 0 + s • b3 1)) _ 0 at hc
      rwa [hfun] at hc
    exact h1.unique h2
  -- Show `dR 1 u (mk3 x y (π/2)) = dR 1 u (mk3 x y 0)` from `u(x, ·, π/2) = u(x, ·, 0)`
  -- on the interior and extending by continuity to `[-L/2, L/2]²`:
  have hd1_eq : dR 1 u (mk3 x y (Real.pi / 2)) = dR 1 u (mk3 x y 0) := by
    have h_int : ∀ x' ∈ Set.Ioo (-L / 2) (L / 2), ∀ y' ∈ Set.Ioo (-L / 2) (L / 2),
        dR 1 u (mk3 x' y' (Real.pi / 2)) = dR 1 u (mk3 x' y' 0) := fun x' hx' y' hy' => by
      have hev : (fun s : ℝ => u (mk3 x' (y' + s) (Real.pi / 2))) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ => u (mk3 x' (y' + s) 0) := by
        have hopen : IsOpen {s : ℝ | y' + s ∈ Set.Ioo (-L / 2) (L / 2)} :=
          isOpen_Ioo.preimage (continuous_const.add continuous_id)
        filter_upwards [hopen.mem_nhds (by simpa using hy')] with s hs
        exact hu_const_θ x' ⟨hx'.1.le, hx'.2.le⟩ (y' + s) ⟨hs.1.le, hs.2.le⟩ (Real.pi / 2)
          ⟨by linarith [Real.pi_pos], le_rfl⟩
      have hdL : HasDerivAt (fun s : ℝ => u (mk3 x' (y' + s) (Real.pi / 2)))
          (dR 1 u (mk3 x' y' (Real.pi / 2))) 0 := by
        have hm : HasDerivAt (fun s : ℝ => mk3 x' y' (Real.pi / 2) + s • b3 1) (b3 1) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add (mk3 x' y' (Real.pi / 2))
        have hfd : HasFDerivAt u (fderiv ℝ u (mk3 x' y' (Real.pi / 2)))
            (mk3 x' y' (Real.pi / 2) + (0 : ℝ) • b3 1) := by
          rw [zero_smul, add_zero]
          exact (hu.differentiable (by simp) (mk3 x' y' (Real.pi / 2))).hasFDerivAt
        have hc := hfd.comp_hasDerivAt (0 : ℝ) hm
        have hfun : (fun s : ℝ => u (mk3 x' y' (Real.pi / 2) + s • b3 1)) =
            fun s : ℝ => u (mk3 x' (y' + s) (Real.pi / 2)) := funext fun s => by
          have hmk : mk3 x' y' (Real.pi / 2) + s • b3 1 = mk3 x' (y' + s) (Real.pi / 2) := by
            ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
          rw [hmk]
        change HasDerivAt (fun s : ℝ => u (mk3 x' y' (Real.pi / 2) + s • b3 1)) _ 0 at hc
        rwa [hfun] at hc
      have hdR : HasDerivAt (fun s : ℝ => u (mk3 x' (y' + s) 0)) (dR 1 u (mk3 x' y' 0)) 0 := by
        have hm : HasDerivAt (fun s : ℝ => mk3 x' y' 0 + s • b3 1) (b3 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add (mk3 x' y' 0)
        have hfd : HasFDerivAt u (fderiv ℝ u (mk3 x' y' 0)) (mk3 x' y' 0 + (0 : ℝ) • b3 1) := by
          rw [zero_smul, add_zero]
          exact (hu.differentiable (by simp) (mk3 x' y' 0)).hasFDerivAt
        have hc := hfd.comp_hasDerivAt (0 : ℝ) hm
        have hfun : (fun s : ℝ => u (mk3 x' y' 0 + s • b3 1)) =
            fun s : ℝ => u (mk3 x' (y' + s) 0) := funext fun s => by
          have hmk : mk3 x' y' 0 + s • b3 1 = mk3 x' (y' + s) 0 := by
            ext k; fin_cases k <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
          rw [hmk]
        change HasDerivAt (fun s : ℝ => u (mk3 x' y' 0 + s • b3 1)) _ 0 at hc
        rwa [hfun] at hc
      exact (hdL.congr_of_eventuallyEq hev.symm).unique hdR
    -- Shrink `(1 - 1/(n+2)) • (x, y)` into the open square `(-L/2, L/2)²` and pass `n → ∞`:
    have htend : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hmem_ioo : ∀ n : ℕ, ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x ∈ Set.Ioo (-L / 2) (L / 2) ∧
        ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y ∈ Set.Ioo (-L / 2) (L / 2) := fun n => by
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      constructor
      · constructor <;> nlinarith [hx.1, hx.2]
      · constructor <;> nlinarith [hy.1, hy.2]
    have hd1c : Continuous (dR 1 u) := (contDiff_dR_mag (n := 2) hu 1).continuous
    have hL : Tendsto (fun n : ℕ => dR 1 u (mk3 (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x)
        (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) (Real.pi / 2))) atTop
        (𝓝 (dR 1 u (mk3 x y (Real.pi / 2)))) := by
      have htx : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x) atTop (𝓝 x) := by
        simpa [one_mul] using htend.mul_const x
      have hty : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) atTop (𝓝 y) := by
        simpa [one_mul] using htend.mul_const y
      have hmk : Tendsto (fun n : ℕ => mk3 (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x)
          (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) (Real.pi / 2)) atTop
          (𝓝 (mk3 x y (Real.pi / 2))) := by
        have h := (continuous_mk3_prod'.tendsto ((x, y), Real.pi / 2)).comp
          ((htx.prodMk_nhds hty).prodMk_nhds (tendsto_const_nhds (x := Real.pi / 2)))
        simpa only [Function.comp_def] using h
      exact (hd1c.tendsto _).comp hmk
    have hR : Tendsto (fun n : ℕ => dR 1 u (mk3 (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x)
        (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) 0)) atTop (𝓝 (dR 1 u (mk3 x y 0))) := by
      have htx : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x) atTop (𝓝 x) := by
        simpa [one_mul] using htend.mul_const x
      have hty : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) atTop (𝓝 y) := by
        simpa [one_mul] using htend.mul_const y
      have hmk : Tendsto (fun n : ℕ => mk3 (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x)
          (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) 0) atTop (𝓝 (mk3 x y 0)) := by
        have h := (continuous_mk3_prod'.tendsto ((x, y), (0 : ℝ))).comp
          ((htx.prodMk_nhds hty).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
        simpa only [Function.comp_def] using h
      exact (hd1c.tendsto _).comp hmk
    have heq_seq : ∀ n : ℕ, dR 1 u (mk3 (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x)
        (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) (Real.pi / 2)) =
        dR 1 u (mk3 (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * x)
        (((1 : ℝ) - 1 / ((n : ℝ) + 2)) * y) 0) := fun n =>
      h_int _ (hmem_ioo n).1 _ (hmem_ioo n).2
    simp_rw [heq_seq] at hL
    exact tendsto_nhds_unique hL hR
  refine ⟨hf_zero x hx y hy, ?_, ?_⟩
  · have ht0 := htrans (mk3 x y 0)
    have hV0 := hVu0 x hx y hy 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have hf0 := hf_zero x hx y hy
    have hxy0 : xy2 (mk3 x y 0) = mk2 x y := by ext k; fin_cases k <;> rfl
    unfold magVfX vfX vfV oneFormEval at ht0
    have h2 : mk3 x y 0 2 = 0 := rfl
    have hV0' : dR 2 u (mk3 x y 0) = 0 := hV0
    rw [hxy0, h2, Real.cos_zero, Real.sin_zero, hV0', hf0] at ht0
    have hEpos : Real.exp (-μ (mk2 x y)) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (-μ (mk2 x y)) * dR 0 u (mk3 x y 0) =
        Real.exp (-μ (mk2 x y)) * (-α₀ (mk2 x y)) := by linarith
    have heq := mul_left_cancel₀ hEpos hmul
    rw [hd_u0_0]; linarith
  · have htp := htrans (mk3 x y (Real.pi / 2))
    have hVp := hVu0 x hx y hy (Real.pi / 2)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hf0 := hf_zero x hx y hy
    have hxyp : xy2 (mk3 x y (Real.pi / 2)) = mk2 x y := by ext k; fin_cases k <;> rfl
    unfold magVfX vfX vfV oneFormEval at htp
    have h2 : mk3 x y (Real.pi / 2) 2 = Real.pi / 2 := rfl
    have hVp' : dR 2 u (mk3 x y (Real.pi / 2)) = 0 := hVp
    rw [hxyp, h2, Real.cos_pi_div_two, Real.sin_pi_div_two, hVp', hf0] at htp
    have hEpos : Real.exp (-μ (mk2 x y)) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (-μ (mk2 x y)) * dR 1 u (mk3 x y (Real.pi / 2)) =
        Real.exp (-μ (mk2 x y)) * (-α₁ (mk2 x y)) := by linarith
    have heq := mul_left_cancel₀ hEpos hmul
    rw [hd_u0_1, ← hd1_eq]; linarith

/-- **3D Slicewise Magnetic X-Ray Solenoidal Injectivity & Global 3D Potential Recovery on
`[-L/2, L/2]³`:**
Given horizontal (`z`-slice) and vertical (`x`-slice) magnetic transport solutions on `[-L/2, L/2]³`
with `K_mag ≤ κ` and `κ * C_P < 1`, we recover `f = 0` everywhere on `[-L/2, L/2]³` AND a SINGLE
global potential `ψ : R3 → ℝ` vanishing on ALL 6 faces of `∂([-L/2, L/2]³)` whose coordinate
derivatives match `(α₀, α₁, α₂)` everywhere on `[-L/2, L/2]³`! -/
theorem magnetic_xray_solenoidal_injective_3D {L κ C_P : ℝ} (hL : 0 < L)
    (hCP : 0 ≤ C_P) (hκ : 0 ≤ κ) (hκCP : κ * C_P < 1)
    {f α₀ α₁ α₂ : R3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁) (hα₂ : ContDiff ℝ 2 α₂)
    {uZ : ℝ → R3 → ℝ} {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      ContDiff ℝ 3 (uZ z) ∧ IsPestovAdmissible L (uZ z) ∧
      smNormSq L (μZ z) (vfV (uZ z)) ≤
        C_P * smNormSq L (μZ z) (magVfX (μZ z) (lamZ z) (vfV (uZ z))) ∧
      ∀ p : R3, magVfX (μZ z) (lamZ z) (uZ z) p =
        -(f (mk3 (p 0) (p 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z))
            (fun q => α₁ (mk3 (q 0) (q 1) z)) p))
    {uX : ℝ → R3 → ℝ} {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      ContDiff ℝ 3 (uX x) ∧ IsPestovAdmissible L (uX x) ∧
      smNormSq L (μX x) (vfV (uX x)) ≤
        C_P * smNormSq L (μX x) (magVfX (μX x) (lamX x) (vfV (uX x))) ∧
      ∀ p : R3, magVfX (μX x) (lamX x) (uX x) p =
        -(f (mk3 x (p 0) (p 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1)))
            (fun q => α₂ (mk3 x (q 0) (q 1))) p)) :
    let ψ : R3 → ℝ := fun p => -uZ (p 2) (mk3 (p 0) (p 1) 0)
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      f (mk3 x y z) = 0 ∧
      ψ (mk3 x y z) = -uX x (mk3 y z 0) ∧
      HasDerivAt (fun s => ψ (mk3 s y z)) (α₀ (mk3 x y z)) x ∧
      HasDerivAt (fun s => ψ (mk3 x s z)) (α₁ (mk3 x y z)) y ∧
      HasDerivWithinAt (fun s => ψ (mk3 x y s)) (α₂ (mk3 x y z)) (Set.Icc (-L / 2) (L / 2)) z) ∧
    (∀ y, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
    (∀ x, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  intro ψ
  have hlinZ : ∀ z : ℝ, ContDiff ℝ 2 (fun q : R2 => mk3 (q 0) (q 1) z) := fun z => by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) z) = fun q => q 0 • b3 0 + q 1 • b3 1 + z • b3 2 :=
      funext fun q => mk3_eq_lin' _ _ _
    rw [heq]
    exact ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      contDiff_const).of_le le_top
  have hlinX : ∀ x : ℝ, ContDiff ℝ 2 (fun q : R2 => mk3 x (q 0) (q 1)) := fun x => by
    have heq : (fun q : R2 => mk3 x (q 0) (q 1)) = fun q => x • b3 0 + q 0 • b3 1 + q 1 • b3 2 :=
      funext fun q => mk3_eq_lin' _ _ _
    rw [heq]
    exact ((contDiff_const.add ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul
      contDiff_const)).add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul
      contDiff_const)).of_le le_top
  have hZ_res : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      let u₀ : R2 → ℝ := fun q => -uZ z (mk3 (q 0) (q 1) 0)
      ContDiff ℝ 3 u₀ ∧
      (∀ y, u₀ (mk2 (L / 2) y) = 0 ∧ u₀ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, u₀ (mk2 x (L / 2)) = 0 ∧ u₀ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧ α₀ (mk3 x y z) = d2 0 u₀ (mk2 x y) ∧
          α₁ (mk3 x y z) = d2 1 u₀ (mk2 x y) := fun z hz => by
    obtain ⟨hμ, hlam, hK, hu, hadm, hp, ht⟩ := hZ z hz
    exact magnetic_xray_solenoidal_injective_2D hL hCP hκ hκCP hμ hlam hK hu hadm hp
      (hf.comp ((hlinZ z).of_le (by norm_num))) (hα₀.comp (hlinZ z)) (hα₁.comp (hlinZ z)) ht
  have hX_res : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      let v₀ : R2 → ℝ := fun q => -uX x (mk3 (q 0) (q 1) 0)
      ContDiff ℝ 3 v₀ ∧
      (∀ z, v₀ (mk2 (L / 2) z) = 0 ∧ v₀ (mk2 (-L / 2) z) = 0) ∧
      (∀ y, v₀ (mk2 y (L / 2)) = 0 ∧ v₀ (mk2 y (-L / 2)) = 0) ∧
      ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧ α₁ (mk3 x y z) = d2 0 v₀ (mk2 y z) ∧
          α₂ (mk3 x y z) = d2 1 v₀ (mk2 y z) := fun x hx => by
    obtain ⟨hμ, hlam, hK, hu, hadm, hp, ht⟩ := hX x hx
    exact magnetic_xray_solenoidal_injective_2D hL hCP hκ hκCP hμ hlam hK hu hadm hp
      (hf.comp ((hlinX x).of_le (by norm_num))) (hα₁.comp (hlinX x)) (hα₂.comp (hlinX x)) ht
  -- Glue `u₀_z(x, y) = v₀_x(y, z)` by integrating `∂_y(u₀_z - v₀_x) = α₁ - α₁ = 0` from `-L/2`!
  have hglue : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      -uZ z (mk3 x y 0) = -uX x (mk3 y z 0) := by
    intro x hx y hy z hz
    have hZc := (hZ_res z hz).1
    have hXc := (hX_res x hx).1
    set g : ℝ → ℝ := fun t => (-uZ z (mk3 x t 0)) - (-uX x (mk3 t z 0))
    have hgd : ∀ t ∈ Set.uIcc (-L / 2) y, HasDerivAt g 0 t := fun t ht => by
      rw [uIcc_of_le hy.1] at ht
      have ht_mem : t ∈ Set.Icc (-L / 2) (L / 2) := ⟨ht.1, le_trans ht.2 hy.2⟩
      have h1 : HasDerivAt (fun s : ℝ => -uZ z (mk3 x s 0)) (α₁ (mk3 x t z)) t := by
        have hm : HasDerivAt (fun s : ℝ => mk2 x s) (e2 1) t := by
          have heq : (fun s : ℝ => mk2 x s) = fun s => x • e2 0 + s • e2 1 :=
            funext fun s => mk2_eq_lin' x s
          rw [heq]; simpa using ((hasDerivAt_id t).smul_const (e2 1)).const_add (x • e2 0)
        have hfd := (hZc.differentiable (by simp) (mk2 x t)).hasFDerivAt.comp_hasDerivAt t hm
        have hval : α₁ (mk3 x t z) =
            fderiv ℝ (fun q : R2 => -uZ z (mk3 (q 0) (q 1) 0)) (mk2 x t) (e2 1) :=
          ((hZ_res z hz).2.2.2 x hx t ht_mem).2.2
        rw [hval]
        simpa [Function.comp_def, mk2] using hfd
      have h2 : HasDerivAt (fun s : ℝ => -uX x (mk3 s z 0)) (α₁ (mk3 x t z)) t := by
        have hm : HasDerivAt (fun s : ℝ => mk2 s z) (e2 0) t := by
          have heq : (fun s : ℝ => mk2 s z) = fun s => s • e2 0 + z • e2 1 :=
            funext fun s => mk2_eq_lin' s z
          rw [heq]; simpa using ((hasDerivAt_id t).smul_const (e2 0)).add_const (z • e2 1)
        have hfd := (hXc.differentiable (by simp) (mk2 t z)).hasFDerivAt.comp_hasDerivAt t hm
        have hval : α₁ (mk3 x t z) =
            fderiv ℝ (fun q : R2 => -uX x (mk3 (q 0) (q 1) 0)) (mk2 t z) (e2 0) :=
          ((hX_res x hx).2.2.2 t ht_mem z hz).2.1
        rw [hval]
        simpa [Function.comp_def, mk2] using hfd
      exact (h1.fun_sub h2).congr_deriv (sub_self _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    have hg0 : g (-L / 2) = 0 := by
      have hz0 : -uZ z (mk3 x (-L / 2) 0) = 0 := by simpa [mk2] using ((hZ_res z hz).2.2.1 x).2
      have hx0 : -uX x (mk3 (-L / 2) z 0) = 0 := by simpa [mk2] using ((hX_res x hx).2.1 z).2
      simp only [g, hz0, hx0, sub_self]
    linarith [hftc, hg0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz
    have hZc := (hZ_res z hz).1
    have hXc := (hX_res x hx).1
    refine ⟨((hZ_res z hz).2.2.2 x hx y hy).1, hglue x hx y hy z hz, ?_, ?_, ?_⟩
    · have hm : HasDerivAt (fun s : ℝ => mk2 s y) (e2 0) x := by
        have heq : (fun s : ℝ => mk2 s y) = fun s => s • e2 0 + y • e2 1 :=
          funext fun s => mk2_eq_lin' s y
        rw [heq]; simpa using ((hasDerivAt_id x).smul_const (e2 0)).add_const (y • e2 1)
      have hfd := (hZc.differentiable (by simp) (mk2 x y)).hasFDerivAt.comp_hasDerivAt x hm
      have hval : α₀ (mk3 x y z) =
          fderiv ℝ (fun q : R2 => -uZ z (mk3 (q 0) (q 1) 0)) (mk2 x y) (e2 0) :=
        ((hZ_res z hz).2.2.2 x hx y hy).2.1
      rw [hval]
      simpa [ψ, Function.comp_def, mk2] using hfd
    · have hm : HasDerivAt (fun s : ℝ => mk2 x s) (e2 1) y := by
        have heq : (fun s : ℝ => mk2 x s) = fun s => x • e2 0 + s • e2 1 :=
          funext fun s => mk2_eq_lin' x s
        rw [heq]; simpa using ((hasDerivAt_id y).smul_const (e2 1)).const_add (x • e2 0)
      have hfd := (hZc.differentiable (by simp) (mk2 x y)).hasFDerivAt.comp_hasDerivAt y hm
      have hval : α₁ (mk3 x y z) =
          fderiv ℝ (fun q : R2 => -uZ z (mk3 (q 0) (q 1) 0)) (mk2 x y) (e2 1) :=
        ((hZ_res z hz).2.2.2 x hx y hy).2.2
      rw [hval]
      simpa [ψ, Function.comp_def, mk2] using hfd
    · have hm : HasDerivAt (fun s : ℝ => mk2 y s) (e2 1) z := by
        have heq : (fun s : ℝ => mk2 y s) = fun s => y • e2 0 + s • e2 1 :=
          funext fun s => mk2_eq_lin' y s
        rw [heq]; simpa using ((hasDerivAt_id z).smul_const (e2 1)).const_add (y • e2 0)
      have hfd := (hXc.differentiable (by simp) (mk2 y z)).hasFDerivAt.comp_hasDerivAt z hm
      have hval : α₂ (mk3 x y z) =
          fderiv ℝ (fun q : R2 => -uX x (mk3 (q 0) (q 1) 0)) (mk2 y z) (e2 1) :=
        ((hX_res x hx).2.2.2 y hy z hz).2.2
      have hdw : HasDerivWithinAt (fun s : ℝ => -uX x (mk3 y s 0)) (α₂ (mk3 x y z))
          (Set.Icc (-L / 2) (L / 2)) z := by
        rw [hval]
        simpa [Function.comp_def, mk2] using hfd.hasDerivWithinAt
      exact hdw.congr (fun s hs => hglue x hx y hy s hs) (hglue x hx y hy z hz)
  · intro y z hz
    exact ⟨by simpa [ψ, mk2] using ((hZ_res z hz).2.1 y).1,
      by simpa [ψ, mk2] using ((hZ_res z hz).2.1 y).2⟩
  · intro x z hz
    exact ⟨by simpa [ψ, mk2] using ((hZ_res z hz).2.2.1 x).1,
      by simpa [ψ, mk2] using ((hZ_res z hz).2.2.1 x).2⟩
  · intro x hx y hy
    have h1 := hglue x hx y hy (L / 2) ⟨by linarith, le_rfl⟩
    have h2 := hglue x hx y hy (-L / 2) ⟨le_rfl, by linarith⟩
    have hv1 : -uX x (mk3 y (L / 2) 0) = 0 := by simpa [mk2] using ((hX_res x hx).2.2.1 y).1
    have hv2 : -uX x (mk3 y (-L / 2) 0) = 0 := by simpa [mk2] using ((hX_res x hx).2.2.1 y).2
    exact ⟨by change -uZ (L / 2) (mk3 x y 0) = 0; rw [h1, hv1],
      by change -uZ (-L / 2) (mk3 x y 0) = 0; rw [h2, hv2]⟩

end MagneticPestov

/-! ## Section 4: Concrete Non-Trivial Magnetic Witnesses (`dA ≠ 0`) -/

section MagneticWitnesses

/-- Uniform 3D magnetic vector potential in symmetric gauge:
`A_b(x₀, x₁, x₂) = (-(b/2) x₁, (b/2) x₀, 0)` for uniform field `B = b e₂` (`dA = b dx₀ ∧ dx₁`). -/
noncomputable def flatCyclotronA (b : ℝ) (x : Ed 3) : Ed 3 :=
  WithLp.toLp 2 (![-(b / 2) * x 1, (b / 2) * x 0, 0] : Fin 3 → ℝ)

/-- Continuous linear map form of `flatCyclotronA b`. -/
noncomputable def flatCyclotronACLM (b : ℝ) : Ed 3 →L[ℝ] Ed 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := flatCyclotronA b
      map_add' := fun x y => by ext i; fin_cases i <;> simp [flatCyclotronA] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [flatCyclotronA] <;> ring }

lemma flatCyclotronA_eq_clm (b : ℝ) : flatCyclotronA b = flatCyclotronACLM b := rfl

lemma contDiff_flatCyclotronA (b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (flatCyclotronA b) :=
  (flatCyclotronACLM b).contDiff

/-- Exact nonzero Lorentz 2-form `dA_b(e₀, e₁) = b` (so `dA_b ≠ 0` whenever `b ≠ 0`). -/
theorem lorentzForm_flatCyclotronA (b : ℝ) (x : Ed 3) :
    lorentzForm (flatCyclotronA b) x (b3 0) (b3 1) = b := by
  have hfd : fderiv ℝ (flatCyclotronA b) x = flatCyclotronACLM b :=
    (flatCyclotronACLM b).hasFDerivAt.fderiv
  unfold lorentzForm
  rw [hfd]
  have h0 : flatCyclotronACLM b (b3 0) = (b / 2) • b3 1 := by
    ext i; fin_cases i <;> simp [flatCyclotronACLM, flatCyclotronA, b3,
      EuclideanSpace.basisFun_apply]
  have h1 : flatCyclotronACLM b (b3 1) = (-(b / 2)) • b3 0 := by
    ext i; fin_cases i <;> simp [flatCyclotronACLM, flatCyclotronA, b3,
      EuclideanSpace.basisFun_apply]
  rw [h0, h1, real_inner_smul_left, real_inner_smul_left]
  have hb0 : ⟪b3 0, b3 0⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, b3, EuclideanSpace.basisFun_apply]
  have hb1 : ⟪b3 1, b3 1⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, b3, EuclideanSpace.basisFun_apply]
  rw [hb0, hb1]; ring

/-- **Witness 1 — Exact 3D Circular Cyclotron Orbit & Landau Gauge Conjugacy (`dA ≠ 0`):**
For any uniform field strength `b ≠ 0` and radius `R ≥ 2 / |b|`:
1. `lorentzForm (flatCyclotronA b) 0 (b3 0) (b3 1) = b ≠ 0` (non-closed 1-form, nonzero magnetic
   field).
2. Starting at `q₀ = (0, b3 0)` (`H_mag = ½`), the global magnetic flow `magFlow` traces the EXACT
   circular cyclotron orbit `x(t) = (sin(b t)/b, (cos(b t) - 1)/b, 0)` for `t ∈ [0, T]`, curving
   strictly away from the straight Euclidean geodesic `(t, 0, 0)` (at `t = π / |b|`,
   `x(t) = (0, -2/b, 0) ≠ (π/|b|, 0, 0)`).
3. Shifting to Landau gauge via `ψ(x) = (b/2) x₀ x₁` preserves the exact spatial cyclotron orbit
   for all `t ∈ ℝ`. -/
theorem magFlow_flatCyclotronA {b R : ℝ} (hb : b ≠ 0) (hR : 0 < R) (hR_big : 2 / |b| ≤ R)
    (T : ℝ) :
    let q₀ : Phase 3 := (0, b3 0)
    let ψ : Ed 3 → ℝ := fun x => (b / 2) * x 0 * x 1
    lorentzForm (flatCyclotronA b) 0 (b3 0) (b3 1) = b ∧
    (∀ s ∈ Set.Icc 0 T,
      (magFlow (isCometric_flat 3) (contDiff_flatCyclotronA b) hR s q₀).1 =
        WithLp.toLp 2 (![Real.sin (b * s) / b, (Real.cos (b * s) - 1) / b, 0] : Fin 3 → ℝ)) ∧
    (∀ s : ℝ,
      (magFlow (isCometric_flat 3)
          ((contDiff_flatCyclotronA b).add (contDiff_gradient (n := (⊤ : ℕ∞)) (μ := ψ) (by
            have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => x 0) :=
              (EuclideanSpace.proj (0 : Fin 3) : Ed 3 →L[ℝ] ℝ).contDiff
            have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => x 1) :=
              (EuclideanSpace.proj (1 : Fin 3) : Ed 3 →L[ℝ] ℝ).contDiff
            exact (contDiff_const.mul h0).mul h1))) hR s (magGaugeShift ψ q₀)).1 =
        (magFlow (isCometric_flat 3) (contDiff_flatCyclotronA b) hR s q₀).1) := by
  dsimp only
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => (b / 2) * x 0 * x 1) := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => x 0) :=
      (EuclideanSpace.proj (0 : Fin 3) : Ed 3 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => x 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : Ed 3 →L[ℝ] ℝ).contDiff
    exact (contDiff_const.mul h0).mul h1
  refine ⟨lorentzForm_flatCyclotronA b 0, ?_, fun s =>
    magFlow_fst_add_gradient (isCometric_flat 3) (contDiff_flatCyclotronA b) hψ_smooth hR s
      (0, b3 0)⟩
  -- Verify explicit cyclotron curve `γ(s) = (x(s), ξ(s))` solves Hamilton's equations inside `B_R`:
  set xC : ℝ → Ed 3 := fun s =>
    WithLp.toLp 2 (![Real.sin (b * s) / b, (Real.cos (b * s) - 1) / b, 0] : Fin 3 → ℝ)
  set ξC : ℝ → Ed 3 := fun s =>
    WithLp.toLp 2 (![(Real.cos (b * s) + 1) / 2, -Real.sin (b * s) / 2, 0] : Fin 3 → ℝ)
  set γ : ℝ → Phase 3 := fun s => (xC s, ξC s)
  have hγ0 : γ 0 = (0, b3 0) := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [γ, xC]
    · ext i; fin_cases i <;> simp [γ, ξC, b3, EuclideanSpace.basisFun_apply]
  have hq0H : magHam (flatCometric 3) (flatCyclotronA b) (0, b3 0) ∈
      Set.Icc (3 / 8 : ℝ) (5 / 8) := by
    have hA0 : flatCyclotronA b 0 = 0 := by ext i; fin_cases i <;> simp [flatCyclotronA]
    have hb0 : ⟪b3 0, b3 0⟫ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, b3, EuclideanSpace.basisFun_apply]
    simp only [magHam, hA0, sub_zero, flatCometric, ContinuousLinearMap.id_apply, hb0]
    constructor <;> norm_num
  have hγ_norm : ∀ s : ℝ, ‖(γ s).1‖ ≤ R := fun s => by
    have hsq : ‖xC s‖ ^ 2 = (2 - 2 * Real.cos (b * s)) / b ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [xC, dotProduct, Fin.sum_univ_three, star_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hcs := Real.sin_sq_add_cos_sq (b * s)
      field_simp [hb]
      linear_combination hcs
    have hcos_ge : -1 ≤ Real.cos (b * s) := Real.neg_one_le_cos (b * s)
    have hsq_le : ‖xC s‖ ^ 2 ≤ (2 / |b|) ^ 2 := by
      rw [hsq, div_pow, sq_abs]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)
    have hle : ‖xC s‖ ≤ 2 / |b| := by
      have hnn : 0 ≤ 2 / |b| := by positivity
      nlinarith [norm_nonneg (xC s)]
    exact hle.trans hR_big
  have hγ_ode : ∀ s : ℝ,
      HasDerivAt γ (hamField (magHam (flatCometric 3) (flatCyclotronA b)) (γ s)) s := by
    intro s
    have hx_lin : xC = fun r => (Real.sin (b * r) / b) • b3 0 +
        ((Real.cos (b * r) - 1) / b) • b3 1 := funext fun r => by
      ext i; fin_cases i <;> simp [xC, b3, EuclideanSpace.basisFun_apply]
    have hξ_lin : ξC = fun r => ((Real.cos (b * r) + 1) / 2) • b3 0 +
        (-Real.sin (b * r) / 2) • b3 1 := funext fun r => by
      ext i; fin_cases i <;> simp [ξC, b3, EuclideanSpace.basisFun_apply]
    have hmul : HasDerivAt (fun r => b * r) b s := by
      simpa using (hasDerivAt_id s).const_mul b
    have hsin_d : HasDerivAt (fun r => Real.sin (b * r)) (Real.cos (b * s) * b) s :=
      (Real.hasDerivAt_sin (b * s)).comp s hmul
    have hcos_d : HasDerivAt (fun r => Real.cos (b * r)) (-Real.sin (b * s) * b) s :=
      (Real.hasDerivAt_cos (b * s)).comp s hmul
    have hdx0 : HasDerivAt (fun r => Real.sin (b * r) / b) (Real.cos (b * s)) s := by
      have h := hsin_d.div_const b
      rwa [mul_div_cancel_right₀ _ hb] at h
    have hdx1 : HasDerivAt (fun r => (Real.cos (b * r) - 1) / b) (-Real.sin (b * s)) s := by
      have h := (hcos_d.sub_const 1).div_const b
      rwa [mul_div_cancel_right₀ _ hb] at h
    have hdx : HasDerivAt xC (Real.cos (b * s) • b3 0 + (-Real.sin (b * s)) • b3 1) s := by
      rw [hx_lin]
      exact (hdx0.smul_const (b3 0)).fun_add (hdx1.smul_const (b3 1))
    have hdξ0 : HasDerivAt (fun r => (Real.cos (b * r) + 1) / 2) (-b * Real.sin (b * s) / 2) s := by
      have h := (hcos_d.add_const 1).div_const 2
      convert h using 1; ring
    have hdξ1 : HasDerivAt (fun r => -Real.sin (b * r) / 2) (-b * Real.cos (b * s) / 2) s := by
      have h := (hsin_d.neg).div_const 2
      convert h using 1; ring
    have hdξ : HasDerivAt ξC
        ((-b * Real.sin (b * s) / 2) • b3 0 + (-b * Real.cos (b * s) / 2) • b3 1) s := by
      rw [hξ_lin]
      exact (hdξ0.smul_const (b3 0)).fun_add (hdξ1.smul_const (b3 1))
    have hpair := hdx.prodMk hdξ
    convert hpair using 1
    unfold hamField
    rw [momGrad_magHam (isCometric_flat 3) (contDiff_flatCyclotronA b),
      posGrad_magHam (isCometric_flat 3) (contDiff_flatCyclotronA b),
      posGrad_flat, zero_sub, neg_neg]
    have hfd : fderiv ℝ (flatCyclotronA b) (xC s) = flatCyclotronACLM b :=
      (flatCyclotronACLM b).hasFDerivAt.fderiv
    have hadj : ContinuousLinearMap.adjoint (flatCyclotronACLM b) = -flatCyclotronACLM b := by
      apply ContinuousLinearMap.ext; intro u
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [neg_apply, EuclideanSpace.inner_eq_star_dotProduct,
        flatCyclotronACLM, dotProduct, Fin.sum_univ_three, star_trivial,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.neg_apply]
      simp only [flatCyclotronA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;>
        simp [γ, xC, ξC, flatCometric, flatCyclotronA, b3, EuclideanSpace.basisFun_apply] <;>
        field_simp [hb] <;> ring
    · rw [hfd, hadj]
      ext i; fin_cases i <;>
        simp [γ, xC, ξC, flatCometric, flatCyclotronACLM, flatCyclotronA, b3,
          EuclideanSpace.basisFun_apply] <;>
        field_simp [hb] <;> ring
  have huniq := hamFlow_eq_of_hamilton (contDiff_magHam (isCometric_flat 3).smooth
    (contDiff_flatCyclotronA b)) hR (isCoerciveOn_magHam (isCometric_flat 3)
    (contDiff_flatCyclotronA b) R) hq0H (T := T) hγ0 (fun s _ => ⟨hγ_norm s, hγ_ode s⟩)
  intro s hs
  exact congrArg Prod.fst (huniq s hs).symm

/-- **Witness 2 — Curved 2D Strictly Negative Magnetic Curvature Witness (`K_mag < 0`, `λ ≠ 0`):**
For `μ(x, y) = x² + y²` and nonzero magnetic intensity `λ(x, y) = 1/2` on `Q₁ = [-1/2, 1/2]²`,
the magnetic Gaussian curvature satisfies `magCurv2D μ lam (mk3 x y θ) < 0` EVERYWHERE on
`[-1/2, 1/2]² × ℝ`, instantiating `magnetic_xray_solenoidal_injective_2D` with `κ = 0`! -/
theorem negMagCurv_witness_2D :
    let μ : R2 → ℝ := fun q => q 0 ^ 2 + q 1 ^ 2
    let lam : R2 → ℝ := fun _ => 1 / 2
    ContDiff ℝ 3 μ ∧ ContDiff ℝ 2 lam ∧
    ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ θ : ℝ,
      magCurv2D μ lam (mk3 x y θ) < 0 := by
  dsimp only
  set μ : R2 → ℝ := fun q => q 0 ^ 2 + q 1 ^ 2
  set lam : R2 → ℝ := fun _ => (1 / 2 : ℝ)
  have h0 : ContDiff ℝ 3 (fun q : R2 => q 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).of_le le_top
  have h1 : ContDiff ℝ 3 (fun q : R2 => q 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).of_le le_top
  have hμ : ContDiff ℝ 3 μ := (h0.pow 2).add (h1.pow 2)
  refine ⟨hμ, contDiff_const, fun x hx y hy θ => ?_⟩
  have hd0 : d2 0 μ = fun q => 2 * q 0 := funext fun q => by
    unfold d2 μ
    have hm : HasDerivAt (fun s : ℝ => mk2 (q 0 + s) (q 1)) (e2 0) 0 := by
      have heq : (fun s : ℝ => mk2 (q 0 + s) (q 1)) = fun s => q + s • e2 0 := funext fun s => by
        ext k; fin_cases k <;> simp [mk2, e2]
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hfd : HasFDerivAt μ (fderiv ℝ μ q) (mk2 (q 0 + 0) (q 1)) := by
      have hq : mk2 (q 0 + 0) (q 1) = q := by ext k; fin_cases k <;> simp [mk2]
      rw [hq]; exact (hμ.differentiable (by simp) q).hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) hm
    have hcomp : HasDerivAt (fun s : ℝ => (q 0 + s) ^ 2 + q 1 ^ 2) (2 * q 0) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).pow 2).add_const (q 1 ^ 2)
      simpa using h
    have hfun : (fun s : ℝ => μ (mk2 (q 0 + s) (q 1))) = fun s => (q 0 + s) ^ 2 + q 1 ^ 2 :=
      funext fun s => by simp [μ, mk2]
    change HasDerivAt (fun s : ℝ => μ (mk2 (q 0 + s) (q 1))) _ 0 at hc
    rw [hfun] at hc
    exact hc.unique hcomp
  have hd1 : d2 1 μ = fun q => 2 * q 1 := funext fun q => by
    unfold d2 μ
    have hm : HasDerivAt (fun s : ℝ => mk2 (q 0) (q 1 + s)) (e2 1) 0 := by
      have heq : (fun s : ℝ => mk2 (q 0) (q 1 + s)) = fun s => q + s • e2 1 := funext fun s => by
        ext k; fin_cases k <;> simp [mk2, e2]
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
    have hfd : HasFDerivAt μ (fderiv ℝ μ q) (mk2 (q 0) (q 1 + 0)) := by
      have hq : mk2 (q 0) (q 1 + 0) = q := by ext k; fin_cases k <;> simp [mk2]
      rw [hq]; exact (hμ.differentiable (by simp) q).hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) hm
    have hcomp : HasDerivAt (fun s : ℝ => q 0 ^ 2 + (q 1 + s) ^ 2) (2 * q 1) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (q 1)).pow 2).const_add (q 0 ^ 2)
      simpa using h
    have hfun : (fun s : ℝ => μ (mk2 (q 0) (q 1 + s))) = fun s => q 0 ^ 2 + (q 1 + s) ^ 2 :=
      funext fun s => by simp [μ, mk2]
    change HasDerivAt (fun s : ℝ => μ (mk2 (q 0) (q 1 + s))) _ 0 at hc
    rw [hfun] at hc
    exact hc.unique hcomp
  have hd00 : ∀ q : R2, d2 0 (d2 0 μ) q = 2 := fun q => by
    rw [hd0]; unfold d2
    have hL : HasFDerivAt (fun z : R2 => 2 * z 0)
        ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)) q :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    rw [hL.fderiv]; simp [e2]
  have hd11 : ∀ q : R2, d2 1 (d2 1 μ) q = 2 := fun q => by
    rw [hd1]; unfold d2
    have hL : HasFDerivAt (fun z : R2 => 2 * z 1)
        ((2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) q :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    rw [hL.fderiv]; simp [e2]
  have hXplam : vfXperp μ (fun _ => (1 / 2 : ℝ)) (mk3 x y θ) = 0 := by
    unfold vfXperp dR; simp
  have hK : gaussCurv2D μ (mk2 x y) = -4 * Real.exp (-2 * (x ^ 2 + y ^ 2)) := by
    unfold gaussCurv2D; rw [hd00, hd11]; simp [μ, mk2]; ring
  have hxy : xy2 (mk3 x y θ) = mk2 x y := by ext k; fin_cases k <;> rfl
  unfold magCurv2D
  rw [hxy, hK]
  have hlam0 : vfXperp μ (fun z => lam (xy2 z)) (mk3 x y θ) = 0 := hXplam
  rw [hlam0, sub_zero]
  -- `x² + y² ≤ 1/2 ⟹ -2(x² + y²) ≥ -1 ⟹ e^{-2(x² + y²)} ≥ e⁻¹ > 1/3 ⟹ -4 e^{-2(x²+y²)} + 1/4 < 0`:
  have hsq : x ^ 2 + y ^ 2 ≤ 1 / 2 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-2 * (x ^ 2 + y ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) he_lt
  have hlam_val : lam (mk2 x y) = 1 / 2 := rfl
  rw [hlam_val]
  linarith

end MagneticWitnesses

end MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D

