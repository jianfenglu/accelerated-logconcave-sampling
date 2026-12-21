import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806SignedLocalField
import ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector
import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
import ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
import ColdStartV13.VisitLocalRankTwoInverse
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackBookLagAssembly

namespace ColdStartV13.V0806SignedLocalObserved
open Filter Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (insertPair)
open ColdStartV13.VisitStackActualGainLag (pairMark)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take observed)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (wide_ports)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitStackBookSourceSmooth (pair_regular)
open ColdStartV13.VisitStackMarkContinuity (mark_joint pairPaid_continuous)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity
local notation "S" C:max => State d (M (Data.p C) h)

theorem at_input (C : Data d) (H : C.H=h+1) (w : N C.p h) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (g₁ g₂ a b : ℝ) (θ : X→B≃ᵐB) (E : S C≃S C)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let ζ' : Reduction C.p (h+1) := H ▸ ζ
    let c := column ζ' s p
    let i := root C w
    let l := List.ofFn (branch C H w).2
    let j := nodeSlot C i (branch C H w)
    let r := radius C.q i.val l
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    ∀ᵐ x ∂Λ.fst, ∀ y : ArraySpace (Total C.p C.H+1) d,
      let o := (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
      let L := pairMark (gibbs (scaledPotential C.U C.a)) r a b θ o (pA (Λ.condKernel x) β e j y)
      cost C w g₁ g₂ a b E θ (rel J k c) (E (take H (x,y)))=ENNReal.ofReal (∑i : Option Bool,‖pairPaid r L i‖^2) := by
  intro ζ' c i l j r β e
  let hA := congrArg (fun j=>Total C.p j+1) H
  let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
  let I := select (p:=C.p) (h:=h)
  have hE : e'=full β (retained C.p (h+1) ζ' s) := by
    have aux {H₀ : ℕ} (H' : H₀=h+1) (ζ₀ : Reduction C.p H₀) :
        ((congrArg (fun j=>Total C.p j+1) H') ▸ full β (retained C.p H₀ ζ₀ s) :
          Fin (Total C.p (h+1)+1)→ℝ)=full β (retained C.p (h+1) (H' ▸ ζ₀) s) := by subst H₀; rfl
    exact aux H ζ
  have hColumn : e' ∘ I=fun j=>β*c j := by
    rw [hE]
    exact (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) C.p1 ζ' hs hp).1
  have hRead (y : ArraySpace (Total C.p (h+1)+1) d) :
      normalizedRead β e' y=(lift (d:=d) c).adjoint (keep I y) := by
    rw [hE]
    exact (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) C.p1 ζ' hs hp).2.1 y
  have hRaw := VisitStackAuxiliaryBPNativeRawCovector.actual Λ J hJ hp c k hk hkP hLaw
  have hβ : β≠0 := (precisionGain_bounds hp).1.ne'
  filter_upwards [hRaw] with x hx
  intro y o L
  let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
  let v := take H (x,y)
  let K := (fderiv ℝ (rel J k c) v).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  have hK (b : ArraySpace (M C.p h) d) :
      K b=inner ℝ (lift (e' ∘ I) (z (Λ.condKernel x) β (normalizedRead β e' y'))) b := by
    change fderiv ℝ (rel J k c) (x,keep I y') (0,b)=_
    rw [hColumn,hRead y',←VisitStackAuxiliaryBPNativeRawCovector.normalized_lift hβ c (keep I y')]
    exact hx (keep I y') b
  have hpA : K.comp (insertPair w)=pA (Λ.condKernel x) β e j y :=
    ContinuousLinearMap.ext (VisitStackAuxiliaryCoefficientWideCovector.actual C H w (Λ.condKernel x) β e y K hK)
  have hW := wide_ports C H w y
  have htr := VisitStackAuxiliaryCoefficientKeepCenter.actual C.frame g₁ g₂ x y' w
  have hcenter : center C.frame x w.val.2.1 (rayPath w.val) y'=center C.frame x i.val l y := by
    have gen (H₀ : ℕ) (e₀ : H₀=h+1) (v : ArraySpace (Total C.p H₀+1) d) :
        center C.frame x w.val.2.1 (rayPath w.val)
          ((congrArg (fun j=>Total C.p j+1) e₀) ▸ v : ArraySpace (Total C.p (h+1)+1) d)=
        center C.frame x w.val.2.1 (rayPath w.val) v := by subst H₀; rfl
    exact gen C.H H y
  have ht : triple C w g₁ g₂ v=o := htr.trans (Prod.ext hcenter hW.symm)
  unfold cost
  rw [E.symm_apply_apply]
  change ENNReal.ofReal (∑b',‖pairPaid r (pairMark _ r a b θ (triple C w g₁ g₂ v) (K.comp (insertPair w))) b'‖^2)=_
  rw [ht,hpA]

theorem measurable_cost (C : Data d) (hh : h≤C.k) (w : N C.p h) (g₁ g₂ a b : ℝ)
    (hg : a^2+b^2<1) (E : S C≃S C) (hI : Continuous E.symm)
    (θ : X→B≃ᵐB) (f : S C→ℝ) (hf : ContDiff ℝ 2 f)
    (hF : ContDiff ℝ 3 (fun y : X×B=>θ y.1 y.2))
    (hi : ContDiff ℝ 3 (fun y : X×B=>(θ y.1).symm y.2)) :
    Measurable (cost C w g₁ g₂ a b E θ f) := by
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let r := radius C.q w.val.2.1 (rayPath w.val)
  have hr : 0<r := (radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)).1
  let T := fun y : S C=>triple C w g₁ g₂ (E.symm y)
  let K := fun y : S C=>((fderiv ℝ f (E.symm y)).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp (insertPair w)
  have hT : Continuous T := (VisitStackAuxiliaryBPRawTriple.actual C hh w g₁ g₂).continuous.comp hI
  have hK : Continuous K := (((hf.continuous_fderiv (by norm_num)).comp hI).clm_comp continuous_const).clm_comp continuous_const
  obtain ⟨hJ,hD⟩ := pair_regular μ hr hg θ hF hi
  have hM : Continuous (fun y : S C=>pairMark μ r a b θ (T y) (K y)) :=
    (mark_joint (fun x=>(θ x).toEquiv) _ (hF.of_le (by norm_num)) hJ hD).comp (hT.prodMk hK)
  exact (Finset.measurable_sum _ (fun l _=>(((pairPaid_continuous r l).comp hM).norm.pow 2).measurable)).ennreal_ofReal

/-- The geometric readout uses the unique actual fitted fibre. -/
theorem fitted (C : Data d) (w : N C.p h) (u : Times) (θ : X→B≃ᵐB) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)
    (∀x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
    ContDiff ℝ 3 (fun y : X×B=>θ y.1 y.2) ∧ ContDiff ℝ 3 (fun y : X×B=>(θ y.1).symm y.2) := by
  intro hr hθ
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨e,_,he,hF,hI⟩ := VisitLocalRankTwoInverse.actual_local_block_diffeomorphism_three
    hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode w.val u
  have eq : (fun x=>(θ x).toEquiv)=e := by
    funext x
    apply Equiv.ext
    intro z
    exact (hθ x z).trans ((he x z).symm)
  change ContDiff ℝ 3 (fun y : X×B=>((fun x=>(θ x).toEquiv) y.1) y.2) ∧
    ContDiff ℝ 3 (fun y : X×B=>((fun x=>(θ x).toEquiv) y.1).symm y.2)
  rw [eq]
  exact ⟨hF,hI⟩

end
end ColdStartV13.V0806SignedLocalObserved
#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.at_input
#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.measurable_cost
#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.fitted
