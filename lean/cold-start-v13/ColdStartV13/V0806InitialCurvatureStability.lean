import ColdStartV13.V0806InitialActiveTranspose
import ColdStartV13.VisitStackDiscreteCurvatureCap
import ColdStartV13.VisitStackHstarNumerics

/-! On the same continuous initial inverse chart the exact root
curvature seminorm remains bounded after inverse transposition.  The
proof first charges the actual defect to the active quadratic form, then
uses its original count and the schedule's strict smallness to absorb it. -/
namespace ColdStartV13.V0806InitialCurvatureStability
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0806SignedAmbientJets (arrayDerivative frozenTranspose)
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ForceMixing (smoothHessian)
open ColdStartV13.VisitInitialFejerSupport (activeRoots)
open ColdStartV13.ComparisonTableTree (rootRadius rootRadius_bounds)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

abbrev H (D : Data d) (x z : X) : X→L[ℝ]X→L[ℝ]ℝ :=
  initialGram D.frame (gibbs (scaledPotential D.U D.a)) (x,z)

private theorem nonneg (D : Data d) (x z v : X) : 0≤H D x z v v := by
  rw [H,initialGram_read]
  apply Finset.sum_nonneg
  intro j _
  obtain ⟨h₁,h₂⟩ := rootRadius_bounds D.p j
  have ho := (v13_normalized_posterior_curvature D.hk D.pars.1 h₁ h₂ D.hsc
    (D.hU.differentiable one_ne_zero) D.hlip D.x₀ D.hmode).2.1 (D.frame.rootSolve x z j) v
  have hk : 0<D.κ := zero_lt_one.trans_le D.hk
  exact (mul_nonneg (div_nonneg D.pars.1.le (add_nonneg hk.le D.pars.1.le)) (sq_nonneg ‖v‖)).trans ho.1

/-- The active initial curvature norm remains stable even in directions
with very little curvature. The measured covector is the whole ambient
transpose of the actual inverse, with only the true root projection
appearing in its active quadratic form. -/
theorem actual (D : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2)) :
    let r : Slots m 0 := .root k
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃ e : Tape X 0≃Tape X 0, let E := chart r hr e
      (∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) ∧
      (∀ y : S,E y=replaceRow (lift (basis k))
        (fun x z=>initialMomentumAt D.frame D.p1 ((2*t,x),z)) y) ∧
      ∀ (x : X) (y u : A) {J : Type} [Fintype J] (b : OrthonormalBasis J ℝ X),
        let R := lift (d:=d) (basis k)
        let z := (e.symm (x,R.adjoint y)).2
        let v := R.adjoint u
        let w := R.adjoint ((arrayDerivative E.symm (x,y)).adjoint u)
        let c := (12*priceC D.q)^2*D.a
        let G := frozenTranspose E y u
        ‖G x‖^2≤c*H D x z v v ∧ hsSq b (fderiv ℝ G x)≤4*c*H D x z v v ∧
          H D x z w w≤4*H D x z v v := by
  intro r hr
  obtain ⟨e,hRead,hE,hPrice⟩ := V0806InitialActiveTranspose.actual D k ht
  let E := chart r hr e
  refine ⟨e,hRead,hE,?_⟩
  intro x y u J iJ b R z v w c G
  have hH : H D x z v v=V0806InitialActiveTranspose.active D x z v :=
    initialGram_read D.frame (gibbs (scaledPotential D.U D.a)) (x,z) v
  have h := hPrice x y u b
  change ‖G x‖^2≤c*V0806InitialActiveTranspose.active D x z v ∧
    hsSq b (fderiv ℝ G x)≤4*c*V0806InitialActiveTranspose.active D x z v at h
  rw [←hH] at h
  refine ⟨h.1,h.2,?_⟩
  let δ := w-v
  have hδ : δ=R.adjoint (G x) := by simp only [δ,w,v,G,frozenTranspose,map_sub]
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit k)
  have hR₀ : ‖R.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    exact opNorm_le_bound _ zero_le_one (fun a=>by
      rw [one_mul, (R.norm_map_iff_adjoint_comp_self).2 hR])
  have hδC : ‖δ‖^2≤c*H D x z v v := by
    rw [hδ]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((R.adjoint.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hR₀)) 2).trans h.1
  have hA : 90≤D.A := by have := D.hA; omega
  let p := 21*D.q⁻¹^2*D.a
  have hp : 0≤p := by dsimp [p]; have := D.pars.1.le; positivity
  have hq₂ : D.q≤1/2 :=
    (ComparisonTableBounds.scheduled_row_inputs hA D.k16 (show D.k=2^D.s from rfl) D.cut).2.2.1
  have small : p*c≤1 := (VisitStackHstarNumerics.prices (n:=0) (card:=0)
    D.frame.q_pos hq₂ hA
    (by simpa only [Nat.cast_zero] using (inv_pos.mpr D.frame.q_pos).le)
    (by simpa only [Nat.cast_zero] using
      mul_nonneg (show (0:ℝ)≤8 by norm_num) (inv_pos.mpr D.frame.q_pos).le)).2.2.2
  have hCap : H D x z δ δ≤p*‖δ‖^2 :=
    VisitStackDiscreteCurvatureCap.scheduled_discrete_cap hA D.k16
      (show D.k=2^D.s from rfl) D.cut (Nat.zero_le D.k) D.hk D.pars.1
      (D.hU.differentiable one_ne_zero) D.hsc D.hlip D.x₀ D.hmode
      D.frame DiscreteH.root (x,z) δ
  have hδH : H D x z δ δ≤H D x z v v := by
    calc
      _ ≤ p*‖δ‖^2 := hCap
      _ ≤ p*(c*H D x z v v) := mul_le_mul_of_nonneg_left hδC hp
      _ ≤ H D x z v v := by rw [←mul_assoc]; exact mul_le_of_le_one_left (nonneg D x z v) small
  have hn := nonneg D x z (v-δ)
  have hw : w=v+δ := by dsimp [δ]; abel
  rw [hw]
  simp only [map_add,add_apply]
  simp only [map_sub,sub_apply] at hn
  linarith only [hn,hδH]

#print axioms actual
end
end ColdStartV13.V0806InitialCurvatureStability

#assert_standard_axioms ColdStartV13.V0806InitialCurvatureStability.actual
