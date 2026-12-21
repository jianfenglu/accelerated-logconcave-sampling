import ColdStartV13.VisitMeanForceZeroGainNativePrices
import ColdStartV13.VisitMeanForceZeroGainIdealNonexpansion
import ColdStartV13.VisitMeanForceZeroGainFittedMoment
import ColdStartV13.VisitMeanForceZeroGainReferenceLaws
import ColdStartV13.VisitMeanForceFiniteTransportAlgebra
import ColdStartV13.VisitMeanForceFiniteCenterMoment

namespace ColdStartV13.VisitMeanForceZeroGainFiniteNative
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ComparisonTableTree ColdStartV13.HeatTail ColdStartV13.TransportFromLSI
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceZeroGainReferenceLaws (reference reference_moment)
open ColdStartV13.VisitCoefficientPhysicalDyadic
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def fitted (C : Data d) (μ : Measure E) (ζ : Reduction C.p C.H) (p : ℝ)
    (i : Root C.p) (l : List (Clock C.p)) (x : E) : Measure E :=
  let β := gain p
  let e := full β (retained C.p C.H ζ 0)
  ((sourceRetainedJoint μ (axis β e) β).fst).map (center C.frame x i.val l)

instance fitted_probability (C : Data d) (μ : Measure E) [IsProbabilityMeasure μ]
    (ζ : Reduction C.p C.H) (p : ℝ) (i : Root C.p) (l : List (Clock C.p)) (x : E) :
    IsProbabilityMeasure (fitted C μ ζ p i l x) := by
  let β := gain p
  let e := full β (retained C.p C.H ζ 0)
  let law := (sourceRetainedJoint μ (axis β e) β).fst
  let _ : IsProbabilityMeasure law := inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (center_cont C.frame x i.val l).measurable.aemeasurable).2 inferInstance

/-- Static finite transport of the true original selected center at
zero gain, conditional on the same fixed position and finite precision.
The root and local fit errors, Gaussian law of native fresh labels, and
ideal nonexpansive update are consumed from their actual proved laws.
The estimate is polynomial in physical depth, not an induction in which
the coupling or conditional row has been replaced by a surrogate. -/
theorem actual (target : ℕ) : ∃ Amin : ℕ,
    ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (μ : Measure (V (Fin d))) [IsProbabilityMeasure μ]
        (ζ : Reduction C.p C.H) {p : ℝ}, 10≤p →
      ∀ (i : Root C.p) (l : List (Clock C.p)), l.length≤C.H-1 →
      ∀ x : V (Fin d),
      let a := ENNReal.ofReal (1+((C.H:ℝ)⁻¹))
      let b := ENNReal.ofReal (1+(C.H:ℝ))
      let e := ENNReal.ofReal (((base C)⁻¹^target)^2)
      primalHalfW2Sq (fitted C μ ζ p i l x) (reference C i l x)≤
        a^l.length*(e+((l.length:ℕ):ℝ≥0∞)*b*e) := by
  obtain ⟨Amin,hLocal⟩ := VisitMeanForceZeroGainNativePrices.step target
  refine ⟨max Amin (max 6602 (2*(2*target+3)+1)),?_⟩
  intro d C hAC μ hμ ζ p hp i l hl x a b e
  have hA : Amin≤C.A := (le_max_left _ _).trans hAC
  have hHuge : 6602≤C.A := ((le_max_left _ _).trans (le_max_right _ _)).trans hAC
  have hPow : 2*(2*target+3)+1≤C.A := ((le_max_right _ _).trans (le_max_right _ _)).trans hAC
  have hH : 0<C.H := by
    have hK := C.k16
    unfold Data.H
    omega
  let z : Prefix C.p C.H := ⟨⟨0,by
    have hK := C.k16
    unfold Data.H
    omega⟩,Fin.elim0⟩
  let ε := (base C)⁻¹
  let η := ((C.H:ℝ)⁻¹)
  have hη : 0<η := inv_pos.mpr (by exact_mod_cast hH)
  have hB : 1+η⁻¹=1+(C.H:ℝ) := by dsimp [η];rw [inv_inv]
  have hβ : 0<gain p := (VisitCoefficientActiveBudget.physical_gain hp).1
  let v := fun l=>fitted C μ ζ p i l x
  let w := fun l=>reference C i l x
  let W := fun l=>primalHalfW2Sq (v l) (w l)
  let ρ := gibbs (scaledPotential C.U C.a)
  let _ : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  have h₀ : W []≤e := by
    have hF : v []=(stdGaussian (V (Fin d))).map (fun z=>C.frame.rootSolve x z i.val) :=
      VisitMeanForceZeroGainFittedStep.root C μ i ζ hp x
    change primalHalfW2Sq (v []) (w [])≤e
    rw [hF]
    simpa only [w,reference,radius,List.length_nil,pow_zero,mul_one,e] using
      VisitMeanForceZeroGainNativePrices.root C i z target hHuge hPow x
  have hStep (j : Clock C.p) (l : List (Clock C.p)) (hl : l.length<C.H-1) :
      W (j::l)≤a*W l+b*e := by
    let historyPrefix : Prefix C.p C.H := ⟨⟨l.length,hl⟩,l.get⟩
    have hlEq : List.ofFn historyPrefix.2=l := List.ofFn_get _
    let r := radius C.q i.val l
    let R := C.q^2
    let S := VisitMeanForceZeroGainFittedStep.kernel C i.val j l
    let K := VisitMeanForceZeroGainIdealStep.kernel ρ r R
    have hr := VisitMeanForceZeroGainReferenceLaws.radius_open C i l
    have hR : 0<R := sq_pos_of_pos C.frame.q_pos
    have hR₁ : R≤1/2 := C.frame.q_ceil
    let _ : IsMarkovKernel K := VisitMeanForceZeroGainIdealStep.markov ρ hr.1 hR hR₁
    have hV : v (j::l)=S ∘ₘ v l := by
      have h := VisitMeanForceZeroGainFittedStep.actual C μ i historyPrefix j ζ hp x
      dsimp only at h
      rw [hlEq] at h
      exact h
    have hW : w (j::l)=K ∘ₘ w l := by
      have hRad : radius C.q i.val (j::l)=r*R := by
        simp only [radius,r,R,List.length_cons,pow_succ,mul_assoc]
      have hh := VisitMeanForceZeroGainIdealStep.actual ρ x hr.1 hr.2 hR hR₁
      change HeatEquation.posterior (heatLaw ρ ((radius C.q i.val (j::l))^2))
        (1-(radius C.q i.val (j::l))^2) x=_
      rw [hRad]
      exact hh.symm
    have hVS : MemLp id 2 (S ∘ₘ v l) := by
      rw [←hV]
      exact VisitMeanForceZeroGainFittedMoment.actual C μ ζ hβ i.val (j::l) x
    have hWK : MemLp id 2 (K ∘ₘ w l) := by rw [←hW]; exact (reference_moment C i (j::l) x).2
    have hSK (u : V (Fin d)) : primalHalfW2Sq (S u) (K u)≤e := by
      have h := hLocal C hA i historyPrefix j u
      dsimp only at h
      rw [hlEq] at h
      exact h
    have hVK : MemLp id 2 (K ∘ₘ v l) :=
      VisitMeanForceFiniteCenterMoment.actual (v l) S K e ENNReal.ofReal_ne_top hVS hSK
    have hNE (u u' : V (Fin d)) : primalHalfW2Sq (K u) (K u')≤ENNReal.ofReal (halfQuadraticCost u u') :=
      VisitMeanForceZeroGainIdealNonexpansion.actual C.hk C.pars.1 hr.1 hr.2.le hR hR₁
        C.hsc C.hU C.hlip C.x₀ C.hmode u u'
    have h := VisitMeanForceFiniteCenterPrice.step S K (v l) (w l) hVS hVK hWK
      (show 0≤(ε^target)^2 from sq_nonneg _) hη hSK hNE
    rw [←hV,←hW,hB] at h
    exact h
  have ha : 1≤a := by
    change 1≤ENNReal.ofReal (1+η)
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hη.le)
  have hAll : ∀ l : List (Clock C.p), l.length≤C.H-1→
      W l≤a^l.length*(e+((l.length:ℕ):ℝ≥0∞)*b*e) := by
    intro l
    induction l with
    | nil => intro _; simpa using h₀
    | cons j l ih =>
      intro hlen
      have hlt : l.length<C.H-1 := by simp only [List.length_cons] at hlen; omega
      have heg : b*e≤a^(l.length+1)*(b*e) := by
        calc
          b*e=1*(b*e) := (one_mul _).symm
          _≤_ := mul_le_mul' (one_le_pow₀ ha) le_rfl
      calc
        _≤a*W l+b*e := hStep j l hlt
        _≤a*(a^l.length*(e+(l.length:ℝ≥0∞)*b*e))+a^(l.length+1)*(b*e) :=
          add_le_add (mul_le_mul' le_rfl (ih hlt.le)) heg
        _=_ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]; ring
  exact hAll l hl
end
end ColdStartV13.VisitMeanForceZeroGainFiniteNative
#print axioms ColdStartV13.VisitMeanForceZeroGainFiniteNative.actual
