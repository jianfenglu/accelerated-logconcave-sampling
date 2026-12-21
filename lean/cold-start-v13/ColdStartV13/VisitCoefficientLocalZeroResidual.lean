import ColdStartV13.VisitCoefficientLocalZeroFibre
import ColdStartV13.VisitFreshLocalResidual
namespace ColdStartV13.VisitCoefficientLocalZeroResidual
open Finset Set MeasureTheory Real ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitFreshFittedClock ColdStartV13.ComparisonTableBounds
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.VisitShift
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem refresh_marks (r : ℝ) (x w g : X) : marksCLM d (Y0 r x w g)=WithLp.toLp 2 (w,g) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> ext k <;> simp [Y0,slots,marksCLM,includeBlock_apply,projectBlock]

theorem energy_read (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (x w g : X) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    (∑ k,(gaussianE C u i a term .residual x w g k)^2) =
      ‖localResidual C.frame hr.1 hr.2 (u i a) (x,w,g)‖^2 := by
  intro hr
  have h (k) : gaussianE C u i a term .residual x w g k =
      includeBlock (some true) (localResidual C.frame hr.1 hr.2 (u i a) (x,w,g)) k := by
    have hz : phi (fun _ : V (Option Bool×Fin d)=>0) k = (fun _=>0) := by funext s;simp [phi]
    simp [gaussianE,bareField,refresh_marks,mtx,gauss,hz]
  simp_rw [h]
  rw [←EuclideanSpace.real_norm_sq_eq,includeBlock_norm]

theorem physical_read (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (x : X) (u : ℝ) (z : X×X) :
    let q := C.q
    let μ := gibbs (scaledPotential C.U C.a)
    let f := GainSkewScalar.axisForce μ (scaledPotential C.U C.a) r x (endpoint (q^2))
    let Cfit := clock false true C.frame hr hr1 x u
    let dG := fun z=>deriv (fun t=>clock true true C.frame hr hr1 x t z) u
    localResidual C.frame hr hr1 u (x,z)=
      (1/2:ℝ) • (meanForce μ (scaledPotential C.U C.a) r x-f (Cfit z))-dG z := by
  intro q μ f Cfit dG
  have hA : 90≤C.A := by have := C.hA;omega
  have hforce (s : ℝ) : C.frame.force s=meanForce μ (scaledPotential C.U C.a) s := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hq : q^2 ≤ 1/2 := C.frame.q_ceil
  have haux : 0≤1-(q^2)^2 := by nlinarith [sq_nonneg q, sq_nonneg (q^2-1/2), mul_self_le_mul_self (sq_nonneg q) hq]
  have hs : sqrt (1-(endpoint (q^2))^2)=q^2 := by rw [endpoint,sq_sqrt haux,sub_sub_cancel,sqrt_sq (sq_nonneg q)]
  change (1/2:ℝ) • (C.frame.force r x-C.frame.force (r*q^2) (x+(r*endpoint (q^2)) • fittedC C.frame hr hr1 u (x,z)))-dG z = _
  simp only [hforce,f,GainSkewScalar.axisForce,hs]
  rfl

def fibre (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (x : X) :=
  ∫⁻ w,∫⁻ g,ENNReal.ofReal (∑ k,(gaussianE C u i a term .residual x w g k)^2) ∂stdGaussian X ∂stdGaussian X

/-- Pure-input price of the actual native local residual. The reference uses the
same physical orbit as the ODE, not an independent draw at the comparison time. -/
theorem actual (C : Data d) (u : C.ClockChoice) (i : Root C.p) (b : Prefix C.p C.H)
    (term : Bool) (x : X) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
    let r := radius C.q i.val (List.ofFn b.2)
    let U' := scaledPotential C.U C.a
    let μ := gibbs U'
    let gain := endpoint (C.q^2)
    let t : ℝ := u i b
    let Γ := (stdGaussian X).prod (stdGaussian X)
    ∃ S : X×X→ℝ→X, ∃ φ : X≃X, (∀ w,φ w=S (x,w) gain) ∧
      (∀ v,S v 0=v.2 ∧ ∀ s∈Icc 0 gain,HasDerivWithinAt (S v)
        (-r • GainSkewScalar.axisForce μ U' r v.1 s (S v s)) (Icc 0 gain) s) ∧
      let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun c=>S (c,w) gain) x))
      let Q := fun w=>GainSkewScalar.axisForce μ U' r x gain (φ w)
      let V := fun z : X×X=>(1/2:ℝ) • (M z.1 z.2,meanForce μ U' r x-Q z.1)
      ∃ Ψ : ℝ→(X×X)→X×X, (∀z,Ψ 0 z=z) ∧ Γ.map (Ψ t)=Γ ∧
        (∀z,HasDerivAt (fun s=>Ψ s z) (V (Ψ t z)) t) ∧
        let Cfit := clock false true C.frame hr.1 hr.2 x t
        let dG := fun z=>deriv (fun s=>clock true true C.frame hr.1 hr.2 x s z) t
        let Cref := fun z=>φ ((Ψ t z).1)
        let dGref := fun z=>(1/2:ℝ) • (meanForce μ U' r x-Q ((Ψ t z).1))
        fibre C u i b term x ≤ ENNReal.ofReal (
          2*((1/2:ℝ)*C.a)^2*(∫ z,‖Cfit z-Cref z‖^2 ∂Γ)+2*(∫ z,‖dG z-dGref z‖^2 ∂Γ)) := by
  intro hr r U' μ gain t Γ
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨S,φ,hφ,hS,Ψ,h0,hΨ⟩ := VisitFreshLocalResidual.actual hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode x
  have ht : t∈Icc (0:ℝ) 1 := (u i b).property
  obtain ⟨hm,hd,hLp,hcost⟩ := hΨ t ht
  refine ⟨S,φ,hφ,hS,?_⟩
  intro M Q V
  refine ⟨Ψ,h0,hm,hd,?_⟩
  intro Cfit dG Cref dGref
  let R := fun z : X×X=>(1/2:ℝ) • (meanForce μ U' r x-GainSkewScalar.axisForce μ U' r x gain (Cfit z))-dG z
  change MemLp R 2 Γ at hLp
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  let G := fun z : X×X=>ENNReal.ofReal (‖R z‖^2)
  have hG : AEMeasurable G Γ := hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he (w g : X) : (∑ k,(gaussianE C u i b term .residual x w g k)^2) = ‖R (w,g)‖^2 :=
    (energy_read C u i b term x w g).trans (congrArg (fun y=>‖y‖^2) (physical_read C hr.1 hr.2 x t (w,g)))
  unfold fibre
  simp_rw [he]
  change (∫⁻ w,∫⁻ g,G (w,g) ∂stdGaussian X ∂stdGaussian X) ≤ _
  rw [←lintegral_prod G hG]
  change (∫⁻ z,ENNReal.ofReal (‖R z‖^2) ∂Γ) ≤ _
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hcost
end
end ColdStartV13.VisitCoefficientLocalZeroResidual
#print axioms ColdStartV13.VisitCoefficientLocalZeroResidual.energy_read
#print axioms ColdStartV13.VisitCoefficientLocalZeroResidual.physical_read
#print axioms ColdStartV13.VisitCoefficientLocalZeroResidual.actual

