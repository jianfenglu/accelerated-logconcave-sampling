import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMaterialAnchor
import ColdStartV13.V0808GainChronologicalLocalCap
import ColdStartV13.V0808GainChronologicalRootFreshFee
import ColdStartV13.V0808GainBookRootCoordinate
import ColdStartV13.VisitFreshInitialLogPrices

/-! The actual s=0 position-error square on the originally selected
chronological chart. The original root coefficient and clock are not
set to zero: only its incoming raw array covector vanishes. -/
namespace ColdStartV13.V0808GainChronologicalZeroLengthEnergy
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitGrid (Cube time tilt)
open ColdStartV13.Quadrature (node)
open ColdStartV13.ComparisonTableTree (radius rootRadius)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot not_spare)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackPaidRiesz (rootPaid)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.V0806NativeMarkedTape (Direct unique)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainChronologicalAnchorRead (zero_length_off root_array_zero)
open ColdStartV13.V0808GainChronologicalRootIdentity (fibre)
open ColdStartV13.V0808GainChronologicalRootMark (rootMark)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.GibbsCurvature
open scoped ENNReal BigOperators RealInnerProductSpace ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "μC" C:max => gibbs (scaledPotential (Data.U C) (Data.a C))

private theorem root_continuous {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (K : Y→ReadIdx n→X) (hK : Continuous K) (j : Bool) :
    Continuous (fun y=>rootMark (K y) j) := by
  induction n with
  | zero => exact (continuous_apply j).comp hK
  | succ n ih =>
    exact ih (fun y a=>K y (.inl a)) (continuous_pi (fun a=>by
      let i : ReadIdx (n+1) := Sum.inl a
      exact (continuous_apply i).comp hK))

set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
theorem actual_uniform :
    ∃ Amin : ℕ,∀ {h d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (j : Option (Cube C.p))
        (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u j E c → Measurable E →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p C.H) {q : ℝ} (hq : 10≤q)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ y,0<k y),
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u j
      let ρ := radius C.q i.val l*
        noiseScale (time C.p (C.q^2) τ.2.1) (tilt (C.q^2) C.L τ.2.2)
      let b := column (H ▸ ζ : Reduction C.p (h+1)) 0 q
      let F := rawLog (μC C) (raw k b)
      let L := fun y=>Real.log (obs E (raw k b) y/ref (μC C) (ρ^2) (lift c).adjoint y)
      let Γ := observed Λ ζ 0 q H E
      let V := fun y=>dx (fderiv ℝ L y)-dx (fderiv ℝ F (E.symm y))
      Continuous V ∧
        (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal (4*(Precision.ε₀ C.A C.k)^4) := by
  obtain ⟨A₀,hA₀⟩ := V0808GainChronologicalMaterialAnchor.actual_uniform 8
  obtain ⟨A₁,hA₁⟩ := V0808GainChronologicalRootFreshFee.fixed_uniform
  refine ⟨max A₀ A₁,?_⟩
  intro h d C hA H w u j E c hMat hE Λ _ ζ q hq k hk hkP i l τ ρ b F L Γ V
  let ζ' : Reduction C.p (h+1) := H ▸ ζ
  have hs : (0:ℝ)∈Icc (0:ℝ) (1/16) := by norm_num
  have hZero := V0808GainChronologicalFreshWord.zero_length C ζ' q
  obtain ⟨K,hK,hRoot,hSplit,hLocal⟩ := hA₀ C ((le_max_left _ _).trans hA) H w u j E c hMat hE
    Λ ζ' hs hq k hk hkP hZero
  have hTransport {H₀ : ℕ} (ζ₀ : Reduction C.p H₀) (h₀ : H₀=h+1) :
      observed Λ ζ₀ 0 q h₀ E=observed Λ (h₀ ▸ ζ₀ : Reduction C.p (h+1)) 0 q rfl E := by
    subst H₀
    rfl
  have hΓ : Γ=observed Λ ζ' 0 q rfl E := hTransport ζ H
  rw [←hΓ] at hLocal
  let A := fun y=>rootMark (K y) false
  let B := fun y=>localSum (K y)
  have hV (y : State d (M C.p h)) : V y=A y+B y := by
    apply ext_inner_right ℝ
    intro z
    rw [show V y=dx (fderiv ℝ L y)-dx (fderiv ℝ F (E.symm y)) from rfl,
      inner_sub_left,inner_add_left]
    exact hSplit y z
  have hAc (j : Bool) : Continuous (fun y : State d (M C.p h)=>rootMark (K y) j) :=
    root_continuous K hK j
  have hBc : Continuous B := by
    simp_rw [B,V0808GainChronologicalLocalMoment.vector_eq]
    exact continuous_finsetSum _ (fun a _=>(continuous_apply _).comp hK)
  have hn : l.length+1≤C.H := by
    change (List.ofFn (branch C H w).2).length+1≤C.H
    rw [List.length_ofFn]
    change w.val.1.val + 1 ≤ C.H
    exact (Nat.succ_le_succ (Nat.le_of_lt w.property.1)).trans (Nat.le_of_eq H.symm)
  have hBpay : (∫⁻ y,ENNReal.ofReal (‖B y‖^2) ∂Γ)≤ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) :=
    V0808GainChronologicalLocalCap.actual C i (branch C H w) hn Γ
      (fun a y=>K y a) (fun a=>((continuous_apply a).comp hK).measurable) hLocal
  let t := node ((2^C.p)^2) i.val/2
  let j₀ := slot (p:=C.p) (h:=h) none
  have ht : t∈Icc (0:ℝ) (1/2) := by
    have hv := QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val
    exact ⟨by dsimp [t]; linarith [hv.1],by dsimp [t]; linarith [hv.2]⟩
  have hA90 : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨θ,hθ,_,_,_,_⟩ := VisitFreshInitialLogPrices.actual_initial_prices hA90 C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hθ' : Matches C t θ := hθ
  have hFibre (z : (Space d)×(Space d)) : θ z.1 z.2=fibre C.frame C.p1 i.val z := by
    have hz := hθ' z.1 z.2
    rw [show 2*t=node ((2^C.p)^2) i.val by dsimp [t]; ring] at hz
    exact hz
  let : IsProbabilityMeasure (μC C) := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  have hMarks (y : State d (M C.p h)) :
      (∑ a : Bool,‖rootMark (K y) a‖^2)=‖rootVec C t θ ((E.symm y).1,readBlock j₀ (E.symm y).2)
        (0:(Space d)→L[ℝ]ℝ)‖^2 := by
    let z := E.symm y
    let Q := (fderiv ℝ F z).comp ((Slots.root j₀).fill (d:=d))
    have hz : b j₀=0 := zero_length_off ζ' q j₀ (not_spare none)
    have hQ : Q.comp (inr ℝ (Space d) (Space d))=0 := root_array_zero (μC C) k hk hkP b z j₀ hz
    have hliteral := Direct.root (μ:=μC C) t (fibre C.frame C.p1 i.val) θ
      (fun x z => hFibre (x,z)) (z.1,peek j₀ z) Q
    have hcanonical := hRoot z
    change Direct (μC C) .root (.root t (fibre C.frame C.p1 i.val))
      (z.1,peek j₀ z) Q (rootMark (K (E z))) at hcanonical
    have hIdent : (rootMark (K (E z)) : Bool→Space d) =
        rootPaid (mark (fun x => (θ x).toEquiv) (rootLog (μC C) t θ) (z.1,peek j₀ z)
          (Q.comp (inr ℝ (Space d) (Space d)))) := unique hcanonical hliteral
    rw [show E z=y from E.apply_symm_apply y,hQ] at hIdent
    rw [hIdent]
    exact V0808GainBookRootCoordinate.root C t θ (z.1,readBlock j₀ z.2) 0
  have hRootMeas : Measurable (fun y : State d (M C.p h)=>
      ENNReal.ofReal (‖rootVec C t θ ((E.symm y).1,readBlock j₀ (E.symm y).2)
        (0:(Space d)→L[ℝ]ℝ)‖^2)) := by
    have hF : Measurable (fun y : State d (M C.p h) =>
        ENNReal.ofReal (∑ a : Bool, ‖rootMark (K y) a‖^2)) :=
      (continuous_finsetSum _ (fun a _=>(hAc a).norm.pow 2)).measurable.ennreal_ofReal
    exact (funext (fun y => congrArg ENNReal.ofReal (hMarks y))) ▸ hF
  have hAAll := hA₁ C ((le_max_right _ _).trans hA) i (branch C H w) ht hq Λ H ζ θ hθ' E hE hRootMeas
  have hApay : (∫⁻ y,ENNReal.ofReal (‖A y‖^2) ∂Γ)≤ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
    rw [show Precision.ε₀ C.A C.k=(base C)⁻¹ from Precision.ε₀_dyadic C.k16 rfl]
    calc
      _ ≤ ∫⁻ y,ENNReal.ofReal (‖rootVec C t θ ((E.symm y).1,readBlock j₀ (E.symm y).2)
          (0:(Space d)→L[ℝ]ℝ)‖^2) ∂Γ := by
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        change ‖rootMark (K y) false‖^2≤_
        rw [←hMarks y]
        exact Finset.single_le_sum (fun a _=>sq_nonneg (‖rootMark (K y) a‖)) (Finset.mem_univ false)
      _ ≤ _ := hAAll
  have hVC : Continuous V := (funext hV).symm ▸ (hAc false).add hBc
  refine ⟨hVC,?_⟩
  let fA : State d (M C.p h)→ℝ≥0∞ := fun y => ENNReal.ofReal (‖A y‖^2)
  let fB : State d (M C.p h)→ℝ≥0∞ := fun y => ENNReal.ofReal (‖B y‖^2)
  have mA : Measurable fA := ((hAc false).norm.pow 2).measurable.ennreal_ofReal
  have mB : Measurable fB := (hBc.norm.pow 2).measurable.ennreal_ofReal
  let ε := Precision.ε₀ C.A C.k
  calc
    _ ≤ ∫⁻ y,2*(ENNReal.ofReal (‖A y‖^2)+ENNReal.ofReal (‖B y‖^2)) ∂Γ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (‖V y‖^2) ≤
        (2:ℝ≥0∞)*(ENNReal.ofReal (‖A y‖^2)+ENNReal.ofReal (‖B y‖^2))
      have hSq : ‖V y‖^2 ≤ (2:ℝ)*(‖A y‖^2+‖B y‖^2) := by
        rw [hV y]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
        nlinarith only [sq_nonneg (‖A y‖-‖B y‖)]
      refine (ENNReal.ofReal_le_ofReal hSq).trans_eq ?_
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat]
    _ = 2*((∫⁻ y,ENNReal.ofReal (‖A y‖^2) ∂Γ)+(∫⁻ y,ENNReal.ofReal (‖B y‖^2) ∂Γ)) := by
      calc
        _ = (2:ℝ≥0∞)*(∫⁻ y,fA y+fB y ∂Γ) :=
          lintegral_const_mul (μ:=Γ) 2 (f:=fun y => fA y+fB y) (mA.add mB)
        _ = _ := congrArg (fun z : ℝ≥0∞ => 2*z) (lintegral_add_left (μ:=Γ) mA fB)
    _ ≤ 2*(ENNReal.ofReal (ε^4)+ENNReal.ofReal (ε^4)) :=
      mul_le_mul' le_rfl (add_le_add hApay hBpay)
    _ = _ := by
      rw [←ENNReal.ofReal_add (pow_nonneg (Precision.ε₀_pos (by have := C.k16; omega)).le 4)
          (pow_nonneg (Precision.ε₀_pos (by have := C.k16; omega)).le 4),
        ←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      congr 1
      ring

set_option linter.unusedVariables false in
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (j : Option (Cube C.p))
        (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u j E c → Measurable E →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p C.H) {q : ℝ} (hq : 10≤q)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ y,0<k y),
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u j
      let ρ := radius C.q i.val l*
        noiseScale (time C.p (C.q^2) τ.2.1) (tilt (C.q^2) C.L τ.2.2)
      let b := column (H ▸ ζ : Reduction C.p (h+1)) 0 q
      let F := rawLog (μC C) (raw k b)
      let L := fun y=>Real.log (obs E (raw k b) y/ref (μC C) (ρ^2) (lift c).adjoint y)
      let Γ := observed Λ ζ 0 q H E
      let V := fun y=>dx (fderiv ℝ L y)-dx (fderiv ℝ F (E.symm y))
      Continuous V ∧
        (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal (4*(Precision.ε₀ C.A C.k)^4) := by
  obtain ⟨A,hA⟩ := actual_uniform
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalZeroLengthEnergy
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroLengthEnergy.actual
#print axioms ColdStartV13.V0808GainChronologicalZeroLengthEnergy.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroLengthEnergy.actual_uniform
