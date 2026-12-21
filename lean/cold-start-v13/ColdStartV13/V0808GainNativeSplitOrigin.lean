import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitPhysicalSourceKernels
import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitReducedSpareLaw
import ColdStartV13.VisitSparePrecisionSpeed
import ColdStartV13.VisitSourceSpareFibreLaw
import ColdStartV13.VisitSpareReadNormalization
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Original β=1 and every finite deterministic precision with one
actual retained source. This only reuses the native draw, compact
restriction and physical spare laws, not momentum price/curvature. -/

namespace ColdStartV13.V0808GainNativeSplitOrigin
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

end ColdStartV13.V0808GainNativeSplitOrigin

/-! The original spare-degraded array at fixed deterministic length, old momentum
and precision has exactly the compact rank-one fill law. Both sides refer to the
same old momentum, not separate choices of a conditional distribution. -/
namespace ColdStartV13.V0808GainNativeSplitOrigin.OriginalDraw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
noncomputable section
variable {d grid h : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d

theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (P : X) :
    let η := physicalCoeffs ζ s
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q := lift (d:=d) (column ζ s p)
    ((stdGaussian A).prod (stdGaussian X)).map
      (attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) P) =
      ((stdGaussian X).prod (stdGaussian A)).map
        (fun z : X×A=>replaceProjection Q (gainRead β (Real.sqrt (1-β^2)) P z.1) z.2) := by
  intro η e β j a Q
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg ζ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hR : 0<1-mass η := by linarith
  have he : e j=Real.sqrt (1-mass η) := @Fin.snoc_last _ (fun _=>ℝ) _ η
  have hpR : 0<e j := he ▸ Real.sqrt_pos.mpr hR
  have hRlo : 127/128≤(e j)^2 := by rw [he,Real.sq_sqrt hR.le];linarith
  let f : A×X→A := attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) P
  let g := gainRead β (Real.sqrt (1-β^2)) P
  let J := fun z : X×A=>z.2+Q z.1
  have hf : Measurable f := by unfold f attenuateSample replaceProjection;fun_prop
  have hg' : Measurable g := by unfold g gainRead;fun_prop
  have hJ : Measurable J := by unfold J;fun_prop
  have hread : Measurable (readAndComplement Q) := Q.adjoint.continuous.measurable.prodMk (remainder Q).continuous.measurable
  have hbase := VisitReducedSpareLaw.source_spare_law e j
    (spareCompletion_unit η (hη.trans (by norm_num))) hpR hRlo hp P
  change ((stdGaussian A).prod (stdGaussian X)).map (readAndComplement Q ∘ f)=
    ((stdGaussian X).map g).prod ((stdGaussian A).map (remainder Q)) at hbase
  have hcomp : J ∘ (readAndComplement Q ∘ f)=f := by
    funext z
    change remainder Q (f z)+Q (Q.adjoint (f z))=f z
    simp only [remainder,sub_apply,id_apply,comp_apply,sub_add_cancel]
  have hmp := Measure.map_prod_map (stdGaussian X) (stdGaussian A) hg' (remainder Q).continuous.measurable
  calc
    ((stdGaussian A).prod (stdGaussian X)).map f =
        ((((stdGaussian A).prod (stdGaussian X)).map (readAndComplement Q ∘ f)).map J) := by
      rw [Measure.map_map hJ (hread.comp hf),hcomp]
    _=(((stdGaussian X).map g).prod ((stdGaussian A).map (remainder Q))).map J := congrArg (fun μ : Measure (X×A)=>μ.map J) hbase
    _=((stdGaussian X).prod (stdGaussian A)).map (J ∘ Prod.map g (remainder Q)) := by
      rw [hmp,Measure.map_map hJ (hg'.prodMap (remainder Q).continuous.measurable)]
    _=_ := by
      congr 1
      funext z
      exact (replaceProjection_split Q (g z.1) z.2).symm

end
end ColdStartV13.V0808GainNativeSplitOrigin.OriginalDraw
#assert_standard_axioms ColdStartV13.V0808GainNativeSplitOrigin.OriginalDraw.actual



/-! The original compact observed law at all admissible precisions arises from
one common (X,P,A) tape. Varying precision moves only its independent last
spare noise. The actual E is applied only after this equality. -/
namespace ColdStartV13.V0808GainNativeSplitOrigin.CompactSpareLaw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.V0808GainNativeSplitOrigin.Draw (fill measurable_fill)
open scoped ENNReal
noncomputable section
variable {d grid h H : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d (n+1)≃State d (n+1)) (hE : Continuous E) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let draw := fun w : (X×X)×(A×X)=>(w.1.1,
      attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) w.1.2 w.2)
    observed Λ ζ s p hH E=(Λ.prod ((stdGaussian A).prod (stdGaussian X))).map (E ∘ draw) := by
  intro η e β j a D
  let σ := Real.sqrt (1-β^2)
  let Q := lift (d:=d) (column (hH ▸ ζ : Reduction grid (h+1)) s p)
  let Γ := stdGaussian X
  let G := stdGaussian A
  have hD : Measurable D := by unfold D attenuateSample replaceProjection;fun_prop
  have hT := measurable_take (grid:=grid) (d:=d) hH
  have hObs : observed Λ ζ s p hH E=(observed Λ ζ s p hH (id : State d (n+1)→State d (n+1))).map E := by
    change (wide Λ ζ s p).map ((E : _→_) ∘ take hH)=((wide Λ ζ s p).map (take hH)).map E
    exact (Measure.map_map hE.measurable hT).symm
  rw [hObs,V0808GainNativeSplitOrigin.Draw.actual Λ hg ζ hH hs hp,
    Measure.map_map hE.measurable (measurable_fill Q)]
  apply Measure.ext_of_lintegral
  intro f hf
  let g : X×X→A→ℝ≥0∞ := fun r y=>f (E (fill Q (r,y)))
  have hgf : Measurable (Function.uncurry g) := hf.comp (hE.measurable.comp (measurable_fill Q))
  let W := observeMomentum (E:=X) β σ
  have hW : Measurable W := by unfold W observeMomentum;fun_prop
  let V := fun r : X×X=>∫⁻ y,g r y ∂G
  have h1 : Measurable V := hgf.lintegral_prod_right'
  rw [lintegral_map hf (hE.measurable.comp (measurable_fill Q)),
    lintegral_map hf (hE.measurable.comp hD)]
  change (∫⁻ z,Function.uncurry g z ∂((Λ.prod Γ).map W).prod G)=
    ∫⁻ z,f (E (D z)) ∂Λ.prod (G.prod Γ)
  calc
    _ = ∫⁻ x,V x ∂(Λ.prod Γ).map W := lintegral_prod (Function.uncurry g) hgf.aemeasurable
    _ = ∫⁻ z,(V ∘ W) z ∂Λ.prod Γ := lintegral_map h1 hW
    _ = ∫⁻ r,∫⁻ u,V (W (r,u)) ∂Γ ∂Λ := lintegral_prod (V ∘ W) (h1.comp hW).aemeasurable
    _ = ∫⁻ r,∫⁻ z,f (E (D (r,z))) ∂G.prod Γ ∂Λ := by
      apply lintegral_congr
      intro r
      let Atest := fun y : A=>f (E (r.1,y))
      let rdraw := attenuateSample (lift (d:=d) e) (lift (basis j)) a (Real.sqrt (1-a^2)) r.2
      let rfill := fun z : X×A=>replaceProjection Q (gainRead β σ r.2 z.1) z.2
      have hm : Measurable Atest := hf.comp (hE.measurable.comp (measurable_const.prodMk measurable_id))
      have hrd : Measurable rdraw := by unfold rdraw attenuateSample replaceProjection;fun_prop
      have hrf : Measurable rfill := by unfold rfill gainRead replaceProjection;fun_prop
      have hlaw := V0808GainNativeSplitOrigin.OriginalDraw.actual hg (hH ▸ ζ : Reduction grid (h+1)) hs hp r.2
      change (G.prod Γ).map rdraw=(Γ.prod G).map rfill at hlaw
      change (∫⁻ u,∫⁻ y,Atest (rfill (u,y)) ∂G ∂Γ)=∫⁻ z,Atest (rdraw z) ∂G.prod Γ
      calc
        _ = ∫⁻ z,(Atest ∘ rfill) z ∂Γ.prod G := (lintegral_prod (Atest ∘ rfill) (hm.comp hrf).aemeasurable).symm
        _ = ∫⁻ y,Atest y ∂(Γ.prod G).map rfill := (lintegral_map hm hrf).symm
        _ = ∫⁻ y,Atest y ∂(G.prod Γ).map rdraw := congrArg (fun μ : Measure A=>∫⁻ y,Atest y ∂μ) hlaw.symm
        _ = _ := lintegral_map hm hrd
    _ = _ := (lintegral_prod (f ∘ E ∘ D) (hf.comp (hE.measurable.comp hD)).aemeasurable).symm


end
end ColdStartV13.V0808GainNativeSplitOrigin.CompactSpareLaw
#assert_standard_axioms ColdStartV13.V0808GainNativeSplitOrigin.CompactSpareLaw.actual

namespace ColdStartV13.V0808GainNativeSplitOrigin.Split
open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
noncomputable section
set_option maxHeartbeats 1500000

def erase {d n : ℕ} (j : Fin n) (x : State d n) := x-atom j (peek j x)
def nonspare {n : ℕ} (η : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.snoc η 0
theorem read_atom {d n : ℕ} (a : Fin n→ℝ) (j : Fin n) (v : Space d) :
    (lift a).adjoint ((atom j v).2)=a j • v := by
  ext i
  simp only [adjoint_apply_coord]
  have hh (k : Fin n) : (atom j v).2 (k,i)=basis j k*v i := lift_apply _ _ _
  simp only [hh,basis,ite_mul,one_mul,zero_mul, mul_ite,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl
theorem read_split {d n : ℕ} (η : Fin n→ℝ) (A : ArraySpace (n+1) d) :
    let ρ := Real.sqrt (1-∑ i,(η i)^2)
    (lift (spareCompletion η)).adjoint A =
      (lift (nonspare η)).adjoint A+ρ • readBlock (Fin.last n) A := by
  intro ρ
  ext j
  change ((lift (spareCompletion η)).adjoint A).ofLp j =
    ((lift (nonspare η)).adjoint A).ofLp j + ρ * (readBlock (Fin.last n) A).ofLp j
  rw [adjoint_apply_coord,adjoint_apply_coord]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [spareCompletion,nonspare,Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero]
  rfl
theorem native_gain {n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p)=
      Real.sqrt (spareVariance (∑i,(η i)^2) p)/Real.sqrt (1-∑ i,(η i)^2) := by
  rw [VisitReducedArrayGainGeometry.reduced_enlarged_spare_gain_exact η hη]
  have hp0 : 0≤p/(1+p) := by positivity
  unfold precisionGain spareVariance
  rw [Real.sq_sqrt hp0]
theorem native_spare {d n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (P : Space d) (A : ArraySpace (n+1) d) (G : Space d) :
    let c := ∑ i,(η i)^2
    let Y := replaceProjection (lift (spareCompletion η)) P A
    let R := (lift (nonspare η)).adjoint Y
    let a := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let S := attenuateSample (lift (spareCompletion η)) (lift (basis (Fin.last n))) a (Real.sqrt (1-a^2)) P (A,G)
    (∀ i : Fin n,readBlock i.castSucc S=readBlock i.castSucc Y) ∧
    readBlock (Fin.last n) S=(Real.sqrt (spareVariance c p)/(1-c)) • (P-R)+(Real.sqrt (1-a^2)) • G := by
  intro c Y R a S
  have hρ : 0<Real.sqrt (1-c) := Real.sqrt_pos.mpr (by change 0<1-∑ i,(η i)^2; linarith)
  have hJ : (lift (d:=d) (spareCompletion η)).adjoint.comp (lift (spareCompletion η))=ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (spareCompletion_unit η (hη.trans (by norm_num)))
  have hR := read_replacement (lift (spareCompletion η)) hJ P A
  have hR' : Real.sqrt (1-c) • readBlock (Fin.last n) Y=P-R := by
    have H := read_split η Y
    dsimp only at H
    rw [show (lift (spareCompletion η)).adjoint Y=P from hR] at H
    rw [H]; dsimp [R,c]; abel
  have hg : a=Real.sqrt (spareVariance c p)/Real.sqrt (1-c) := native_gain η hη hp
  refine ⟨?_,?_⟩
  · intro i
    ext j
    change S (i.castSucc,j)=Y (i.castSucc,j)
    rw [attenuation_changes_only_spare (spareCompletion η) (Fin.last n) a _ P (A,G) (i.castSucc,j)]
    exact ite_eq_right (Fin.castSucc_ne_last i)
  · have he : readBlock (Fin.last n) S = a • readBlock (Fin.last n) Y+(Real.sqrt (1-a^2)) • G := by
      ext j
      change S (Fin.last n,j)=a*Y (Fin.last n,j)+(Real.sqrt (1-a^2))*G j
      rw [attenuation_changes_only_spare (spareCompletion η) (Fin.last n) a _ P (A,G) (Fin.last n,j)]
      simp only [ite_true]
      rfl
    rw [he]
    have hcoeff : a=(Real.sqrt (spareVariance c p)/(1-c))*Real.sqrt (1-c) := by
      rw [hg]
      have hs : Real.sqrt (1-c) * Real.sqrt (1-c)=1-c := by
        rw [←pow_two,Real.sq_sqrt (Real.sqrt_pos.mp hρ).le]
      field_simp [hρ.ne',show 1-c≠0 from (Real.sqrt_pos.mp hρ).ne']
      rw [pow_two,hs]
    rw [show a • readBlock (Fin.last n) Y=
      (Real.sqrt (spareVariance c p)/(1-c)) • (Real.sqrt (1-c) • readBlock (Fin.last n) Y) from by rw [smul_smul,←hcoeff]]
    rw [hR']
def split {d n : ℕ} (j : Fin n) (x : State d n) : State d n×Space d := (erase j x,peek j x)

theorem erase_cont {d n : ℕ} (j : Fin n) : Continuous (erase (d:=d) j) := by
  unfold erase
  fun_prop

theorem split_cont {d n : ℕ} (j : Fin n) : Continuous (split (d:=d) j) :=
  (erase_cont j).prodMk (peek j).continuous

theorem split_C {d n : ℕ} (C : State d n≃State d n) (j : Fin n)
    (hs : ∀x,peek j (C x)=peek j x)
    (ht : ∀x u,C (x+atom j u)=C x+atom j u) (x : State d n) :
    split j (C x)=(C (erase j x),peek j x) := by
  have h := ht x (-peek j x)
  rw [map_neg,←sub_eq_add_neg,←sub_eq_add_neg] at h
  exact Prod.ext (by unfold split erase; rw [hs,h]) (hs x)

theorem erase_last_eq {d n : ℕ} (X : Space d) (Y S : ArraySpace (n+1) d)
    (h : ∀i : Fin n,readBlock i.castSucc S=readBlock i.castSucc Y) :
    erase (Fin.last n) (X,S)=erase (Fin.last n) (X,Y) := by
  apply Prod.ext (by rfl)
  ext ij
  obtain ⟨i,j⟩ := ij
  change S (i,j)-basis (Fin.last n) i * (readBlock (Fin.last n) S) j =
    Y (i,j)-basis (Fin.last n) i * (readBlock (Fin.last n) Y) j
  induction i using Fin.lastCases with
  | last => simp [basis,readBlock_apply]
  | cast i =>
      have hi := congrArg (fun w : Space d=>w j) (h i)
      simp only [basis,Fin.castSucc_ne_last,↓reduceIte,zero_mul,sub_zero]
      exact hi

def contraction {d n : ℕ} (η : Fin n→ℝ) : State d (n+1)→L[ℝ]Space d :=
  (lift (nonspare η)).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)

theorem contraction_erase {d n : ℕ} (η : Fin n→ℝ) (x : State d (n+1)) :
    contraction η (erase (Fin.last n) x)=contraction η x := by
  have hz (u : Space d) : contraction η (atom (Fin.last n) u)=0 := by
    change (lift (nonspare η)).adjoint (atom (Fin.last n) u).2=0
    rw [read_atom]
    simp [nonspare]
  rw [erase,map_sub,hz,sub_zero]

def latentMap {R : Type*} {d n : ℕ} (B : R→ArraySpace (n+1) d) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (z : (Space d×Space d)×R) : State d (n+1)×Space d :=
  let Y := replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2)
  (C (erase (Fin.last n) (z.1.2,Y)),z.1.1)

theorem latent_measurable {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) :
    Measurable (latentMap B η C) := by
  let Y := fun z : (Space d×Space d)×ArraySpace (n+1) d =>
    (C (erase (Fin.last n) (z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 z.2)),z.1.1)
  have hY : Continuous Y := by
    unfold Y replaceProjection
    exact (hC.comp ((erase_cont _).comp (by fun_prop))).prodMk (by fun_prop)
  exact hY.measurable.comp (measurable_id.prodMap hB)

def lawSource {R : Type*} [MeasurableSpace R] {d n : ℕ} (B : R→ArraySpace (n+1) d) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (ρ : Measure (Space d×Space d)) (τ : Measure R) :
    Measure (State d (n+1)×Space d) :=
  (ρ.prod τ).map (latentMap B η C)

theorem lawSource_prob {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    IsProbabilityMeasure (lawSource B η C ρ τ) := 
  (Measure.isProbabilityMeasure_map_iff (latent_measurable B hB η C hC).aemeasurable).2 inferInstance

theorem joint {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    let M := lawSource B η C ρ τ
    letI := lawSource_prob B hB η C hC ρ τ
    ∀ {p : ℝ}, 10≤p →
    let c := ∑i,(η i)^2
    let j := Fin.last n
    let a := spareGain (spareCompletion η) j (precisionGain p)
    let raw := (ρ.prod (τ.prod (stdGaussian (Space d)))).map
      (fun z : (Space d×Space d)×(R×Space d) =>
        (z.1.2,attenuateSample (lift (spareCompletion η)) (lift (basis j)) a (Real.sqrt (1-a^2))
          z.1.1 (B z.2.1,z.2.2)))
    (raw.map C).map (split j) =
      M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>c) (contraction η ∘ C.symm) p := by
  intro M p hp c j a raw
  let Γ := stdGaussian (Space d)
  let S := fun z : (Space d×Space d)×(R×Space d) =>
    (z.1.2,attenuateSample (lift (spareCompletion η)) (lift (basis j)) a (Real.sqrt (1-a^2))
      z.1.1 (B z.2.1,z.2.2))
  let m := (contraction η ∘ C.symm)
  let A : ((Space d×Space d)×R)×Space d ≃ᵐ (Space d×Space d)×(R×Space d) := MeasurableEquiv.prodAssoc
  let G := fun z : (State d (n+1)×Space d)×Space d=>
    (z.1.1,sourceSpareRow c p (m z.1.1) (z.1.2,z.2))
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hL := latent_measurable B hB η C hC
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ τ
  have hG : Measurable G := by
    unfold G sourceSpareRow
    exact (measurable_fst.comp measurable_fst).prodMk (by fun_prop)
  have hS : Measurable S := by
    unfold S attenuateSample replaceProjection
    fun_prop
  change (((ρ.prod (τ.prod Γ)).map S).map C).map (split j) =
    M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>c) m p
  rw [Measure.map_map (split_cont j).measurable hC.measurable,
    Measure.map_map ((split_cont j).measurable.comp hC.measurable) hS,
    ←(measurePreserving_prodAssoc ρ τ Γ).map_eq,
    Measure.map_map (((split_cont j).measurable.comp hC.measurable).comp hS) A.measurable]
  calc
    _ = ((ρ.prod τ).prod Γ).map (G ∘ (Prod.map (latentMap B η C) id)) := by
      congr 1
      funext z
      have h := native_spare η hη hp z.1.1.1 (B z.1.2) z.2
      rcases h with ⟨hE,hP⟩
      change split j (C (S (A z)))=G (Prod.map (latentMap B η C) id z)
      rw [split_C C j hs ht]
      let Y := replaceProjection (lift (spareCompletion η)) z.1.1.1 (B z.1.2)
      change (C (erase j (S (A z))),peek j (S (A z))) =
        (C (erase j (z.1.1.2,Y)),sourceSpareRow c p (contraction η (C.symm (C (erase j (z.1.1.2,Y))))) (z.1.1.1,z.2))
      rw [Equiv.symm_apply_apply,contraction_erase]
      apply Prod.ext
      · exact congrArg C (erase_last_eq z.1.1.2 _ _ hE)
      · change _ = sourceSpareRow c p (contraction η (z.1.1.2,Y)) (z.1.1.1,z.2)
        have hgain : retainedGain c p = a := (native_gain η hη hp).symm
        unfold sourceSpareRow
        rw [hgain]
        exact hP
    _ = (M.prod Γ).map G := by
      rw [←Measure.map_map hG (hL.prodMap measurable_id),
        ←Measure.map_prod_map _ _ hL measurable_id,Measure.map_id]
      rfl
    _ = _ := by
      conv_lhs => rw [←M.disintegrate M.condKernel]
      exact sourceSpareJoint_eq M.fst M.condKernel measurable_const hm p

variable {d grid h H : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (hsp : ∀ y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ht : ∀ y z,E (y+atom (Fin.last n) z)=E y+atom (Fin.last n) z) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    ∀ p,10≤p → (observed Λ ζ s p hH E).map (split (Fin.last n)) =
      M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>∑i,(η i)^2) m p := by
  intro η m ρ M p hp
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs _ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg _ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hj := joint id measurable_id η hη E hE hI hsp ht ρ (stdGaussian A) hp
  let e := spareCompletion η
  let j := Fin.last n
  let a := spareGain e j (precisionGain p)
  let D := fun z : (X×X)×(A×X)=>(z.1.2,attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) z.1.1 z.2)
  let S₀ : (X×X)×(A×X)→(X×X)×(A×X) := Prod.map Prod.swap id
  let γ := (stdGaussian A).prod (stdGaussian X)
  have hD : Measurable D := by unfold D attenuateSample replaceProjection;fun_prop
  have hS : Measurable S₀ := measurable_swap.prodMap measurable_id
  have hμ : (Λ.prod γ).map S₀=ρ.prod γ := by
    simpa [S₀,ρ] using (Measure.map_prod_map Λ γ measurable_swap measurable_id).symm
  change (((ρ.prod γ).map D).map E).map (split j)=_ at hj
  rw [V0808GainNativeSplitOrigin.CompactSpareLaw.actual Λ hg ζ hH hs hp E hE]
  rw [←hμ,Measure.map_map hD hS,Measure.map_map hE.measurable (hD.comp hS)] at hj
  exact hj

end
end ColdStartV13.V0808GainNativeSplitOrigin.Split
#assert_standard_axioms ColdStartV13.V0808GainNativeSplitOrigin.Split.actual

namespace ColdStartV13.V0808GainNativeSplitOrigin.Unit
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitSpareReadNormalization ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.V0808GainNativeSplitOrigin.Split
noncomputable section
set_option maxHeartbeats 1500000

theorem retaining_product {A E V : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V]
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A E) [IsMarkovKernel K]
    (F : A×E→V) (hF : Measurable F) :
    (ν ⊗ₘ K).map (fun z=>(z.1,F z)) = ν ⊗ₘ retainingMap K F := by
  let G := fun z : A×E=>(z.1,F z)
  let : IsMarkovKernel (retainingMap K F) := retainingMap_markov K hF
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_fst.prodMk hF)]
  change (∫⁻ z,f (G z) ∂ν ⊗ₘ K)=_
  have hG : Measurable (f ∘ G) := hf.comp (measurable_fst.prodMk hF)
  change (∫⁻ z,(f ∘ G) z ∂ν ⊗ₘ K)=_
  rw [Measure.lintegral_compProd hG,Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hfa : Measurable (fun b : V=>f (a,b)) := hf.comp measurable_prodMk_left
  have hFa : Measurable (fun b : E=>F (a,b)) := hF.comp measurable_prodMk_left
  rw [retainingMap_apply K hF,lintegral_map hfa hFa]
  rfl

theorem native_unit {d n : ℕ} (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (A : ArraySpace (n+1) d) (P : Space d) :
    let Y := replaceProjection (lift (spareCompletion η)) P A
    readBlock (Fin.last n) Y =
      retainedResidual (∑i,(η i)^2) (contraction η ((0:Space d),Y)) P := by
  intro Y
  have hJ : (lift (d:=d) (spareCompletion η)).adjoint.comp (lift (spareCompletion η))=ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (spareCompletion_unit η (hη.trans (by norm_num)))
  have hR := read_replacement (lift (spareCompletion η)) hJ P A
  have hs := read_split η Y
  have hS : contraction η ((0:Space d),Y) + Real.sqrt (1-∑i,(η i)^2) • readBlock (Fin.last n) Y=P :=
    hs.symm.trans hR
  exact full_spare_eq_residual (by linarith) _ _ _ hS

theorem unit_joint {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    let M := lawSource B η C ρ τ
    letI := lawSource_prob B hB η C hC ρ τ
    let U := (ρ.prod τ).map (fun z : (Space d×Space d)×R=>
      (z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2)))
    (U.map C).map (split (Fin.last n)) =
      M.fst ⊗ₘ sourceSparePrior M.condKernel (fun _=>∑i,(η i)^2) (contraction η ∘ C.symm) := by
  intro M U
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ τ
  let j := Fin.last n
  let c := ∑i,(η i)^2
  let m := contraction η ∘ C.symm
  let H := fun z : (Space d×Space d)×R=>(z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2))
  let L := fun z : State d (n+1)×Space d=>retainedResidual c (m z.1) z.2
  have hH : Measurable H := by unfold H replaceProjection; fun_prop
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hL : Measurable L := by unfold L retainedResidual; fun_prop
  have hM := latent_measurable B hB η C hC
  have hG := measurable_fst.prodMk hL
  change (((ρ.prod τ).map H).map C).map (split j) = M.fst ⊗ₘ retainingMap M.condKernel L
  rw [Measure.map_map (split_cont j).measurable hC.measurable,
    Measure.map_map ((split_cont j).measurable.comp hC.measurable) hH,
    ←retaining_product M.fst M.condKernel L hL,M.disintegrate M.condKernel]
  change _ = ((ρ.prod τ).map (latentMap B η C)).map (fun z=>(z.1,L z))
  rw [Measure.map_map hG hM]
  congr 1
  funext z
  change split j (C (H z)) = (C (erase j (H z)),L (latentMap B η C z))
  rw [split_C C j hs ht]
  apply Prod.ext
  · rfl
  · change peek j (H z)=retainedResidual c (contraction η (C.symm (C (erase j (H z))))) z.1.1
    rw [Equiv.symm_apply_apply,contraction_erase]
    exact native_unit η hη (B z.2) z.1.1
end
end ColdStartV13.V0808GainNativeSplitOrigin.Unit

namespace ColdStartV13.V0808GainNativeSplitOrigin
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSparePrior sourceSpareKernel)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.V0808GainNativeSplitOrigin.Split (split contraction lawSource lawSource_prob)
noncomputable section
variable {d n grid H h : ℕ}
local notation "X" => Space d
local notation "m" => (VisitActualTraceSlots.physicalCount grid h+VisitStackAuxiliaryFullLabels.size grid h)
local notation "A" => ArraySpace (m+1) d
local notation "S" => State d (m+1)

/-- The literal original beta-one draw, in the phase-swapped order used
by the original native latent-source kernel. -/
def unitRaw (ρ : Measure (X×X)) (η : Fin n→ℝ) : Measure (State d (n+1)) :=
  (ρ.prod (stdGaussian (ArraySpace (n+1) d))).map
    (fun z : (X×X)×ArraySpace (n+1) d=>(z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 z.2))

/-- Both genuine split laws use the one original retained source M,
same marked column, same phase and exactly the same physical E. -/
theorem selected (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (hsp : ∀y,peek (Fin.last m) (E y)=peek (Fin.last m) y)
    (ht : ∀y z,E (y+atom (Fin.last m) z)=E y+atom (Fin.last m) z) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let ρ := Λ.map Prod.swap
    let K := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure K := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    ((unitRaw ρ η).map E).map (split (Fin.last m)) =
      K.fst ⊗ₘ sourceSparePrior K.condKernel (fun _=>∑i,(η i)^2) (contraction η ∘ E.symm) ∧
    ∀ p≥10,(observed Λ ζ s p hH E).map (split (Fin.last m)) =
      K.fst ⊗ₘ sourceSpareKernel K.condKernel (fun _=>∑i,(η i)^2) (contraction η ∘ E.symm) p := by
  intro η ρ K
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure K := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  have hη : ∑i,(η i)^2≤1/128 := by
    change mass (physicalCoeffs _ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg _ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  refine ⟨?_,?_⟩
  · exact Unit.unit_joint id measurable_id η hη E hE hI hsp ht ρ (stdGaussian A)
  · exact Split.actual Λ hg ζ hH hs E hE hI hsp ht

end
end ColdStartV13.V0808GainNativeSplitOrigin
#assert_standard_axioms ColdStartV13.V0808GainNativeSplitOrigin.Unit.unit_joint
#assert_standard_axioms ColdStartV13.V0808GainNativeSplitOrigin.Split.actual
#assert_standard_axioms ColdStartV13.V0808GainNativeSplitOrigin.selected
#print axioms ColdStartV13.V0808GainNativeSplitOrigin.selected
