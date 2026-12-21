import ColdStartV13.VisitImpulseEntropyNativeCore
import ColdStartV13.ClockWeightedDivergence
import ColdStartV13.VisitTerminalAllVisitChart
import ColdStartV13.LocalZeroGainBlock
import Mathlib.Analysis.Calculus.ParametricIntegral
import ColdStartV13.VisitTerminalAllLayers
import ColdStartV13.VisitActualRetainedSource

namespace ColdStartV13.VisitImpulseDefectClock
open MeasureTheory Filter Set ContinuousLinearMap
open ColdStartV13.ClockWeightedDivergence
open scoped Topology
noncomputable section

variable {Ω B : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- Taking a finite precision is only an analysis read. A defect that
factors through the exactly retained side has the same expectation
under either genuine raw measure. -/
theorem retained_value {S : Type*} [MeasurableSpace S] (P Q : Measure Ω)
    (r : Ω→S) (hr : Measurable r) (he : P.map r=Q.map r)
    (j : S→ℝ) (hj : Measurable j) :
    (∫ x,j (r x) ∂P)=∫ x,j (r x) ∂Q := by
  rw [←integral_map hr.aemeasurable hj.aestronglyMeasurable,he,
    integral_map hr.aemeasurable hj.aestronglyMeasurable]

/-- Differential bookkeeping of the canonical signed clock defect.
The local signed formula is the fixed-input derivative of the true
log-Jacobian defect; weighted IBP replaces it by the relative score
on the *same* output law. The skew field is tested against the
relative log density, not assumed independent of the score. -/
theorem paired (P : Measure Ω)
    (base : Measure B) [base.IsAddHaarMeasure] (T : Ω→B) (hT : Measurable T)
    (U J : B→ℝ) (hU : Differentiable ℝ U) (hLaw : P.map T=law base U)
    (V Δ S : B→B) (hV : Differentiable ℝ V) (hv : ∀ x,V x=Δ x+S x)
    (hZ : Integrable (fun x=>Real.exp (-U x)) base)
    (hU₂ : MemLp (fderiv ℝ U) 2 (law base U)) (hV₂ : MemLp V 2 (law base U))
    (hdV : Integrable (fun x=>‖fderiv ℝ V x‖) (law base U))
    (hjV : Integrable (fun x=>fderiv ℝ J x (V x)) (law base U))
    (hdiv : Integrable (divergence V) (law base U))
    (hUV : Integrable (fun x=>fderiv ℝ U x (V x)) (law base U))
    (hDelta : Integrable (fun x=>(fderiv ℝ J x-fderiv ℝ U x) (Δ x)) (law base U))
    (hS : Integrable (fun x=>(fderiv ℝ J x-fderiv ℝ U x) (S x)) (law base U))
    (hSkew : (∫ x,(fderiv ℝ J x-fderiv ℝ U x) (S x) ∂law base U)=0)
    (j j' : ℝ→Ω→ℝ) (t : ℝ) {I : Set ℝ} {D : Ω→ℝ}
    (hI : I∈𝓝 t) (hm : ∀ᶠ u in 𝓝 t,AEStronglyMeasurable (j u) P)
    (hi : Integrable (j t) P) (hm' : AEStronglyMeasurable (j' t) P)
    (hbd : ∀ᵐ x ∂P,∀ u∈I, ‖j' u x‖≤D x) (hD : Integrable D P)
    (hd : ∀ᵐ x ∂P,∀ u∈I,HasDerivAt (fun r=>j r x) (j' u x) u)
    (hExact : ∀ᵐ x ∂P,j' t x=fderiv ℝ J (T x) (V (T x))-divergence V (T x)) :
    HasDerivAt (fun u=>∫ x,j u x ∂P)
      (∫ x,(fderiv ℝ J x-fderiv ℝ U x) (Δ x) ∂law base U) t := by
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI hm hi hm' hbd hD hd).2
  have hjdiv : Integrable (fun x=>fderiv ℝ J x (V x)-divergence V x) (P.map T) := by
    rw [hLaw]
    exact hjV.sub hdiv
  have hDiv := divergence_weighted_ibp base U V hU hV hZ hU₂ hV₂ hdV
  have he : (∫ x,j' t x ∂P)=(∫ x,(fderiv ℝ J x-fderiv ℝ U x) (Δ x) ∂law base U) := by
    calc
      _ = ∫ z,fderiv ℝ J z (V z)-divergence V z ∂law base U := by
        rw [←hLaw,integral_map hT.aemeasurable hjdiv.aestronglyMeasurable]
        exact integral_congr_ae hExact
      _ = ∫ z,(fderiv ℝ J z-fderiv ℝ U z) (V z) ∂law base U := by
        simp only [sub_apply,integral_sub hjV hdiv,integral_sub hjV hUV,hDiv]
      _ = _ := by
        simp only [hv,map_add,integral_add hDelta hS,hSkew,add_zero]
  rwa [he] at hder

end
end ColdStartV13.VisitImpulseDefectClock

#print axioms ColdStartV13.VisitImpulseDefectClock.paired


namespace ColdStartV13.VisitImpulseLocalZeroRead

open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitFiniteRayEnvelope
noncomputable section

/-- The terminal zero-gain chart uses the identical fitted pair whose
conditional Gaussian reference RN was already checked. -/
theorem actual {p d depth : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (w : Ray p depth) (z : Input p (depth+1) d) :
    let hr := radius_bounds F.q_pos F.q_ceil w.2.1 (rayPath w)
    actualLocalReadout F g₁ g₂ w zeroGain z =
      phi0 F hr.1 hr.2 1 (centerRay F g₁ g₂ w z,(actualW w z,actualG g₁ g₂ w z)) := by
  intro hr
  rw [phi0_eq]
  rw [zeroRowG_eq p q L (radius q w.2.1 (rayPath w)) 1]
  simp only [actualLocalReadout,localReadout,zeroGain,zeroRowW_eq,
    LocalZeroGainBlock.actualForce,actualLocalTableForce]

end
end ColdStartV13.VisitImpulseLocalZeroRead

#print axioms ColdStartV13.VisitImpulseLocalZeroRead.actual


namespace ColdStartV13.VisitImpulseEntropyEndpoint
open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.VisitImpulseSourceEntropy ColdStartV13.VisitImpulseEntropyChain
open scoped ENNReal
noncomputable section

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => Space d
local notation "A" => ArraySpace n d

/-- Fixed-length physical entropy estimate on the original β=1 source.
The only defect inputs are the literal ordered local charts and last
initial chart/shear. No extra entropy budget for the lifted Gaussian
array enters, and the returned target is the original π_{1-b²}⊗γ. -/
theorem fixed_length (P : Measure (X×X)) [IsProbabilityMeasure P]
    (Pbase : Measure X) [IsProbabilityMeasure Pbase]
    (γ : Measure Ω) [IsProbabilityMeasure γ]
    (U : Ω→A) (hUm : Measurable U) (hU : HasLaw U (stdGaussian A) γ)
    (e : Fin n→ℝ) (j : Fin n) (he : ∑ i,e i^2=1)
    {c s : ℝ} (hc : c∈Icc (0:ℝ) 1) (hs : s∈Ioo (-1:ℝ) 1) (hej : e j=s)
    (hH : klDiv P ((heatLaw Pbase 1).prod (stdGaussian X))≠⊤) :
    let b := c*s
    let Q := lift (d:=d) e
    let f := lift (d:=d) (basis j)
    let raw := liftInput P γ U Q
    let R := (heatLaw Pbase 1).prod (stdGaussian A)
    let S := (heatLaw Pbase (1-c^2)).prod (stdGaussian A)
    ∀(localSteps : List (Step (X×A))) (_ : valid R raw localSteps)
      (root : (X×A)≃ᵐ(X×A)) (_ : R.map root≪S)
      (jr : (X×A)→ℝ)
      (_ : (fun x=>llr (R.map root) S (root x)) =ᵐ[R] jr)
      (_ : Integrable jr (raw.map (run localSteps))),
        let r := fun z : X×A=>(z.1+b • Q.adjoint z.2-c • f.adjoint z.2,Q.adjoint z.2)
        let law := (raw.map (root ∘ run localSteps)).map r
        klDiv law ((heatLaw Pbase (1-b^2)).prod (stdGaussian X))≠⊤ ∧
          (klDiv law ((heatLaw Pbase (1-b^2)).prod (stdGaussian X))).toReal-
            (klDiv P ((heatLaw Pbase 1).prod (stdGaussian X))).toReal ≤
              ∫ x,(defect localSteps x+jr (run localSteps x)) ∂raw := by
  intro b Q f raw R S localSteps hl root hr jr hj hI
  dsimp only
  let : IsProbabilityMeasure (heatLaw Pbase 1) := isProbabilityMeasure_heatLaw Pbase _
  let : IsProbabilityMeasure (heatLaw Pbase (1-c^2)) := isProbabilityMeasure_heatLaw Pbase _
  let V := fun z : (X×X)×Ω=>(z.1.1,VisitRankOneGaussian.replaceProjection Q z.1.2 (U z.2))
  have hm : Measurable V := by dsimp only [V,VisitRankOneGaussian.replaceProjection];fun_prop
  let : IsProbabilityMeasure raw := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure ((heatLaw Pbase 1).prod (stdGaussian A)))
  let : IsProbabilityMeasure S := inferInstanceAs (IsProbabilityMeasure ((heatLaw Pbase (1-c^2)).prod (stdGaussian A)))
  have hsrc : klDiv raw R=klDiv P ((heatLaw Pbase 1).prod (stdGaussian X)) :=
    source_entropy P (heatLaw Pbase 1) γ U hUm hU Q (lift_isometry e he)
  have hFin : klDiv raw R≠⊤ := hsrc.symm ▸ hH
  have hac : raw≪R := by
    by_contra hn
    exact hFin (klDiv_of_not_ac hn)
  let r := fun z : X×A=>(z.1+b • Q.adjoint z.2-c • f.adjoint z.2,Q.adjoint z.2)
  have hrm : Measurable r := by dsimp only [r];fun_prop
  have href : S.map r=(heatLaw Pbase (1-b^2)).prod (stdGaussian X) :=
    VisitImpulseReferenceRead.actual_read Pbase e j he hc hs hej
  obtain ⟨h1,h2⟩ := read_terminal raw R S localSteps hac (llr_int_of_finite hFin) hl root hr jr hj hI r hrm
  rw [href] at h1 h2
  rw [hsrc] at h2
  exact ⟨h1,sub_le_iff_le_add.mpr (h2.trans_eq (add_comm _ _))⟩

end
end ColdStartV13.VisitImpulseEntropyEndpoint

#print axioms ColdStartV13.VisitImpulseEntropyEndpoint.fixed_length


namespace ColdStartV13.VisitImpulseLayerFactor
open ColdStartV13.VisitTerminalAllLayers
noncomputable section
variable {I S B Z : Type*} [DecidableEq I] [NormedAddCommGroup B]

/-- Update one genuine row, with every other row untouched. At equal
depth the earlier-center read ignores both the updated and read row. -/
def one (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (i : I) (x : Bank S I B) : Bank S I B :=
  (x.1,fun j=>if j=i then F i (center i (earlier level (level i) x)) (x.2 i) else x.2 j)

theorem earlier_one (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (i : I) (x : Bank S I B) {k : ℕ} (hk : k≤level i) :
    earlier level k (one level center F i x)=earlier level k x := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j=i
  · subst j
    have hj : ¬level i<k := not_lt.mpr hk
    simp [earlier,hj]
  · simp [earlier,one,h]

def equiv (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B≃B) (i : I) :
    Bank S I B≃Bank S I B where
  toFun := one level center (fun i z=>F i z) i
  invFun := one level center (fun i z=>(F i z).symm) i
  left_inv x := by
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j=i
    · subst j
      simp only [one]
      have he := earlier_one level center (fun i z=>F i z) i x le_rfl
      change (F i (center i (earlier level (level i) (one level center (fun i z=>F i z) i x)))).symm
        (F i (center i (earlier level (level i) x)) (x.2 i))=x.2 i
      rw [he,Equiv.symm_apply_apply]
    · simp [one,h]
  right_inv x := by
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j=i
    · subst j
      simp only [one]
      have he := earlier_one level center (fun i z=>(F i z).symm) i x le_rfl
      change F i (center i (earlier level (level i) (one level center (fun i z=>(F i z).symm) i x)))
        ((F i (center i (earlier level (level i) x))).symm (x.2 i))=x.2 i
      rw [he,Equiv.apply_symm_apply]
    · simp [one,h]

def seq (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B) : List I→Bank S I B→Bank S I B
  | [],x=>x
  | i::is,x=>seq level center F is (one level center F i x)

theorem seq_fst (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (l : List I) (x : Bank S I B) : (seq level center F l x).1=x.1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih _

theorem seq_row (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (l : List I) (hN : l.Nodup) (hL : l.Pairwise (fun i j=>level j≤level i))
    (x : Bank S I B) (j : I) :
    (seq level center F l x).2 j=
      if j∈l then F j (center j (earlier level (level j) x)) (x.2 j) else x.2 j := by
  induction l generalizing x with
  | nil => simp [seq]
  | cons i l ih =>
    obtain ⟨hi,hNl⟩ := List.nodup_cons.mp hN
    obtain ⟨hk,hLl⟩ := List.pairwise_cons.mp hL
    rw [seq,ih hNl hLl]
    by_cases hji : j=i
    · subst j
      simp [hi,one]
    · by_cases hmem : j∈l
      · simp only [hmem,ite_true,List.mem_cons,hji,false_or]
        rw [earlier_one level center F i x (hk j hmem)]
        simp [one,hji]
      · simp [hmem,hji,one]

/-- Exact factorization of the already verified terminal all-visits
chart. This is a semantic equality, so entropy may telescope over the
one-row charts without replacing or re-evaluating any raw ancestor. -/
theorem eq_tree (level : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B≃B)
    (depth : ℕ) (l : List I) (hN : l.Nodup)
    (hL : l.Pairwise (fun i j=>level j≤level i)) (hmem : ∀ i,i∈l ↔ level i<depth)
    (x : Bank S I B) :
    seq level center (fun i z=>F i z) l x=full level center F depth x := by
  apply Prod.ext
  · rw [seq_fst,unchanged]
  · funext i
    rw [seq_row level center _ l hN hL x i,every_row]
    simp only [hmem]

end
end ColdStartV13.VisitImpulseLayerFactor

#print axioms ColdStartV13.VisitImpulseLayerFactor.eq_tree


namespace ColdStartV13.VisitImpulseDefectPrecision
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitNativeRetainedAffine
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitPhysicalSourceKernels
open scoped ENNReal ProbabilityTheory
noncomputable section

/-- The exact H-law uses β=1. The expectation of the *same raw
log defect* can nevertheless be read at any auxiliary p, because
only the spare is attenuated. This compares to the true unattenuated
law, not merely another finite-precision surrogate. -/
theorem unchanged {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ]
    (τ : Measure R) [IsProbabilityMeasure τ]
    (D : State d (n+1)→ℝ) (hm : Measurable D)
    (hD : ∀x y,D (x+atom (Fin.last n) y)=D x)
    {p : ℝ} (hp : 10≤p) :
    let J := Fin.last n
    let Q := lift (d:=d) (spareCompletion η)
    let a := spareGain (spareCompletion η) J (precisionGain p)
    let P₁ := (ρ.prod τ).map (fun z : (Space d×Space d)×R=>
      (z.1.2,replaceProjection Q z.1.1 (B z.2)))
    let Pp := (ρ.prod (τ.prod (stdGaussian (Space d)))).map
      (fun z : (Space d×Space d)×(R×Space d)=>
        (z.1.2,attenuateSample Q (lift (basis J)) a (Real.sqrt (1-a^2))
          z.1.1 (B z.2.1,z.2.2)))
    (∫ z,D z ∂P₁)=∫ z,D z ∂Pp := by
  intro J Q a P₁ Pp
  let M := lawSource B η C ρ τ
  let O := fun z : State d (n+1)=>erase J (C z)
  have hO : Measurable O := (erase_cont J).measurable.comp hC.measurable
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ τ
  have h₁ : P₁.map O=M.fst := by
    let U := fun z : (Space d×Space d)×R=>(z.1.2,replaceProjection Q z.1.1 (B z.2))
    have hU : Measurable U := by dsimp only [U,replaceProjection];fun_prop
    change ((ρ.prod τ).map U).map O = ((ρ.prod τ).map (latentMap B η C)).map Prod.fst
    rw [Measure.map_map hO hU,Measure.map_map measurable_fst (latent_measurable B hB η C hC)]
    congr 1
    funext z
    simpa only [O,U,Q,J,latentMap,split,Function.comp_apply] using congrArg Prod.fst (split_C C J hs ht (U z))
  have hp' : Pp.map O=M.fst := by
    have h : (Pp.map C).map (split J) = M.fst ⊗ₘ
        sourceSpareKernel M.condKernel (fun _=>∑ i,(η i)^2) (contraction η ∘ C.symm) p :=
      joint B hB η hη C hC hI hs ht ρ τ hp
    have hA : ((Pp.map C).map (split J)).fst=Pp.map O := by
      rw [Measure.fst,Measure.map_map measurable_fst (split_cont J).measurable,
        Measure.map_map (measurable_fst.comp (split_cont J).measurable) hC.measurable]
      rfl
    have hm' : Measurable (contraction η ∘ C.symm) :=
      (contraction η).continuous.measurable.comp hI.measurable
    let : IsMarkovKernel (sourceSpareKernel M.condKernel (fun _=>∑ i,(η i)^2)
        (contraction η ∘ C.symm) p) := sourceSpareKernel_markov M.condKernel measurable_const hm' p
    rw [←hA,h]
    exact Measure.fst_compProd _ _
  let payoff := D ∘ C.symm
  have hPay : Measurable payoff := hm.comp hI.measurable
  have hE : (fun z=>payoff (O z))=D := by
    funext z
    have h := congrArg Prod.fst (split_C C J hs ht z)
    change erase J (C z)=C (erase J z) at h
    change D (C.symm (erase J (C z)))=D z
    rw [h,C.symm_apply_apply,erase,sub_eq_add_neg,←map_neg]
    exact hD z (-peek J z)
  rw [←hE,←integral_map hO.aemeasurable hPay.aestronglyMeasurable,h₁,←hp',
    integral_map hO.aemeasurable hPay.aestronglyMeasurable]

end
end ColdStartV13.VisitImpulseDefectPrecision

#print axioms ColdStartV13.VisitImpulseDefectPrecision.unchanged

