# Positive-Curvature Magnetic X-Ray & Boundary-Action Deformation Rigidity in 2D & Slice-Foliated 3D Cubes (`K_mag > 0`, `κ T² < 1`) (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization breaking the `K_mag ≤ 0` barrier in magnetic inverse problems (**Dairbekov–Paternain–Stefanov–Uhlmann 2007**, *Adv. Math.* 216, `doi:10.1016/j.aim.2007.05.014`) with **zero assumed transport solution `u`** and **zero assumed Poincaré constant `C_P`**:

1. **`magnetic_xray_injective_positive_curv_2d`** & **`magnetic_xray_injective_positive_curv_3d`** — 2D curved and 3D slice-foliated cube magnetic X-ray solenoidal injectivity directly from vanishing magnetic geodesic integral data under `K_mag ≤ κ` with `κ T² < 1` (allowing strictly positive magnetic curvature `K_mag > 0`).
2. **`mag_boundary_action_deformation_rigidity_positive_curv_2d`** & **`mag_boundary_action_deformation_rigidity_positive_curv_3d`** — 2D curved and 3D slice-foliated cube magnetic boundary-action deformation rigidity derived from exact first variation of the Mañé magnetic action functional `magCurveAction2D`.
3. **`concrete_positive_magnetic_curvature_witness`** — Zero-hypothesis explicit `C^∞` 2D magnetic system on `Q₁` with strictly positive magnetic curvature `K_mag(0, 0, π/2) = +3/1250 > 0`, non-trivial magnetic field `λ`, exact curl relation, `K_mag ≤ 9/500`, `(9/500) T² < 1`, and all flow, convexity, and uniform escape hypotheses satisfied unconditionally.

> **Scope notes:** The 2D theorems and positive-curvature witness operate along full 2D curved conformal-metric magnetic geodesics (`magFlowEq2D`, `magCurveAction2D`). The **3D cube theorems (`_3d`) formulate slice-foliated 3D rigidity**: their hypotheses assume 2D planar magnetic X-ray / 2D Mañé boundary-action data independently on every horizontal `z`-slice (`z ∈ [-L/2, L/2]`) and every vertical `x`-slice (`x ∈ [-L/2, L/2]`), gluing the resulting 2D potentials into a global 3D potential `ψ` (`∇ψ = α`), rather than integrating along general 3D Lorentz trajectories in `Q_L³ × S²`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
