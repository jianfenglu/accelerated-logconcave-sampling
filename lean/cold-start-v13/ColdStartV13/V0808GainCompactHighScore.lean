import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitReducedSpareLaw

/-! Same original compact high-precision normalized score, not a surrogate moment. -/
namespace ColdStartV13.V0808GainCompactHighScore
namespace Iso
open Set Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d grid h : ℕ}
local notation "X" => Space d

/-- Isometric normalized read of the deterministic-length compact
original rank-one coefficient, including the true spare. -/
theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let Q := lift (d:=d) (column ζ s p)
    Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X := by
  intro Q
  let η := physicalCoeffs ζ s
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last (VisitActualTraceSlots.physicalCount grid h+VisitStackAuxiliaryFullLabels.size grid h)
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg ζ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have h₁ : mass η≤1 := hη.trans (by norm_num)
  have hR0 : 0<1-mass η := by linarith
  have he : e j=√(1-mass η) := @Fin.snoc_last _ (fun _=>ℝ) _ η
  have hSp : 0<e j := he ▸ Real.sqrt_pos.2 hR0
  have hRlo : 127/128≤(e j)^2 := by rw [he,Real.sq_sqrt hR0.le];linarith
  obtain ⟨hβ,hβlo,hβhi⟩ := precisionGain_bounds hp
  have hLow : 1-(e j)^2≤β^2 := by dsimp [β];linarith
  obtain ⟨_,hCol⟩ := column_geometry e j β (spareCompletion_unit η h₁) hSp hLow hβhi hβ
  exact lift_isometry _ hCol

end

end Iso
namespace Draw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualPhaseMomentumL2 (actual_observed_cond fibre_eq)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed compact_integral)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d

/-- The actual law used by the coefficient prices has the standard
independent remainder and its own normalized retained OU read. -/
theorem canonical (μ : Measure X) [IsProbabilityMeasure μ] (Q : X→L[ℝ]A) (β : ℝ) :
    (sourceRetainedJoint μ Q β).fst =
      ((retainedLaw μ β).prod (stdGaussian A)).map
        (fun z=>replaceProjection Q z.1 z.2) := by
  let f := fun a : X×A=>replaceProjection Q a.1 a.2
  let obs := fun a : X×X=>β • a.1+√(1-β^2) • a.2
  have hf : Measurable f := by unfold f replaceProjection; fun_prop
  have ho : Measurable obs := by unfold obs; fun_prop
  unfold sourceRetainedJoint Measure.fst retainedLaw
  rw [Measure.map_map measurable_fst (by unfold replaceProjection;fun_prop)]
  have hprod := Measure.map_prod_map (μ.prod (stdGaussian X)) (stdGaussian A) ho measurable_id
  rw [Measure.map_id] at hprod
  rw [hprod,Measure.map_map hf (ho.prodMap measurable_id)]
  rfl


def fill (Q : X→L[ℝ]A) (z : (X×X)×A) : State d (M grid h) :=
  (z.1.1,replaceProjection Q z.1.2 z.2)

theorem measurable_fill (Q : X→L[ℝ]A) : Measurable (fill Q) := by
  unfold fill replaceProjection
  fun_prop

/-- The exact fixed-length compact raw bank is reconstructed from the
actual previous phase OU read and the independent original normal
complement. No comparison Gaussian replacement of the phase occurs. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := precisionGain p
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    observed Λ ζ s p hH (id : State d (M grid h)→State d (M grid h))=
      ((momentumObservedLaw Λ β (√(1-β^2))).prod (stdGaussian A)).map (fill (lift b)) := by
  intro β b
  let Q := lift (d:=d) b
  have hβ : 0<β := (precisionGain_bounds hp).1
  have hb : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using (precisionGain_bounds hp).2.2)
  have hfill : Measurable (fill Q) := measurable_fill Q
  refine Measure.ext_of_lintegral _ (fun G hG=>?_ )
  rw [lintegral_map hG hfill]
  let F := fun z : (X×X)×A=>G (fill Q z)
  let V := fun w : X×X=>∫⁻ y,F (w,y) ∂stdGaussian A
  have hF : Measurable F := hG.comp hfill
  have hV : Measurable V := hF.lintegral_prod_right'
  have hInt := Measure.lintegral_compProd (μ:=Λ.fst)
    (κ:=VisitActualPhaseMomentumL2.fibre Λ.condKernel β) (f:=V) hV
  calc
    _=∫⁻ x,∫⁻ y,G (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) Q β).fst ∂Λ.fst :=
      compact_integral Λ hg ζ hs hp hH id measurable_id G hG
    _=∫⁻ x,∫⁻ w,V (x,w) ∂VisitActualPhaseMomentumL2.fibre Λ.condKernel β x ∂Λ.fst := by
      apply lintegral_congr
      intro x
      let μ := Λ.condKernel x
      let Gx := fun y : A=>G (x,y)
      let R := fun u : X×A=>replaceProjection Q u.1 u.2
      have hGx : Measurable Gx := hG.comp (measurable_const.prodMk measurable_id)
      have hR : Measurable R := by unfold R replaceProjection; fun_prop
      have hJ : Measurable (Gx ∘ R) := hGx.comp hR
      rw [canonical μ Q β,lintegral_map hGx hR,
        fibre_eq Λ.condKernel hβ hb x]
      exact lintegral_prod (Gx ∘ R) hJ.aemeasurable
    _=∫⁻ w,V w ∂momentumObservedLaw Λ β (√(1-β^2)) := by
      rw [actual_observed_cond Λ hβ hb]
      exact hInt.symm
    _=_ := (lintegral_prod F hF.aemeasurable).symm

end

end Draw

open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualPhaseMomentumL2 (score phase_energy continuous_score)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas observedMark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.V0808GainCompactHighScore.Draw (fill measurable_fill)
open ColdStartV13.VisitRankOneGaussian (replaceProjection read_replacement)
open scoped ENNReal ContDiff
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d
local notation "S" => State d (M grid h)

/-- Same actual retained momentum law read off the deterministic
fixed-length native chart, with no repeat selection of the spare. -/
theorem read (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    (observed Λ ζ s p hH E).map (rawRead b ∘ E.symm)=
      momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) := by
  intro b
  let Q := lift (d:=d) b
  let μ := momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))
  let ζ' : Reduction grid (h+1) := hH ▸ ζ
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X :=
    Iso.actual (d:=d) (grid:=grid) (h:=h) hg ζ' hs hp
  have hObs : (observed Λ ζ s p hH (id : S→S)).map E=observed Λ ζ s p hH E := by
    let T : X×ArraySpace (ColdStartV13.ClockScheduledRetainedColumn.Total grid H+1) d→S :=
      take (grid:=grid) (d:=d) hH
    have hT : Measurable T := measurable_take (grid:=grid) (d:=d) hH
    change ((wide Λ ζ s p).map T).map (⇑E)=(wide Λ ζ s p).map ((⇑E : S→S) ∘ T)
    exact Measure.map_map hE.measurable hT
  have hC : Measurable (rawRead b ∘ E.symm) := (rawRead_meas b).comp hI.measurable
  have hc : (rawRead b ∘ E.symm) ∘ E=rawRead b := funext
    (fun z=>congrArg (rawRead b) (E.symm_apply_apply z))
  rw [←hObs,Measure.map_map hC hE.measurable,hc,
    Draw.actual Λ hg ζ hH hs hp,
    Measure.map_map (rawRead_meas b) (measurable_fill Q)]
  have hr : rawRead b ∘ fill Q=Prod.fst := by
    funext z
    exact Prod.ext rfl (read_replacement Q hQ z.1.2 z.2)
  rw [hr]
  change (μ.prod (stdGaussian A)).map Prod.fst=μ
  exact measurePreserving_fst.map_eq

/-- Real same-law normalized momentum moment, usable on the entire
original Ω support before the actual physical W operator is applied. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    let K := (klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    (∫⁻ v,ENNReal.ofReal (‖observedMark k p b E v‖^2) ∂observed Λ ζ s p hH E)≤
      ENNReal.ofReal (3*p)*ENNReal.ofReal K := by
  intro b K
  let T := rawRead b ∘ E.symm
  let F : X×X→ℝ≥0∞ := fun z=>ENNReal.ofReal (‖score k p z‖^2)
  have hT : Measurable T := (rawRead_meas b).comp hI.measurable
  have hF : Measurable F := ((continuous_score k hk hkP p).norm.pow 2).measurable.ennreal_ofReal
  have hEq (y : S) : ‖observedMark k p b E y‖=‖score k p (T y)‖ :=
    (toDual ℝ X).symm.norm_map _
  simp_rw [hEq]
  change (∫⁻ y,F (T y) ∂observed Λ ζ s p hH E)≤_
  rw [←lintegral_map hF hT,read Λ hg ζ hH hs hp E hE hI]
  exact phase_energy Λ ν hKL hp k hk hkP hLaw

theorem high_L2 (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :

    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    MemLp (observedMark k p b E) 2 (observed Λ ζ s p hH E) := by
  intro b
  have hQ := actual Λ ν hKL hg ζ hH hs hp E hE hI k hk hkP hLaw
  have hM := (VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b E hI k hk hkP).measurable
  have hft := lt_of_le_of_lt hQ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).2
  exact ⟨hM.norm.aestronglyMeasurable.pow 2,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>sq_nonneg _))).mpr hft⟩

end
end ColdStartV13.V0808GainCompactHighScore
#assert_standard_axioms ColdStartV13.V0808GainCompactHighScore.Draw.actual
#print axioms ColdStartV13.V0808GainCompactHighScore.Draw.actual
#assert_standard_axioms ColdStartV13.V0808GainCompactHighScore.read
#print axioms ColdStartV13.V0808GainCompactHighScore.read
#assert_standard_axioms ColdStartV13.V0808GainCompactHighScore.actual
#print axioms ColdStartV13.V0808GainCompactHighScore.actual
#assert_standard_axioms ColdStartV13.V0808GainCompactHighScore.high_L2
#print axioms ColdStartV13.V0808GainCompactHighScore.high_L2
