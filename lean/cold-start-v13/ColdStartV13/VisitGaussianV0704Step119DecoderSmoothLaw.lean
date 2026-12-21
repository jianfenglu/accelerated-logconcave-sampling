import ColdStartV13.VisitGaussianV0704Step117DecoderCommonMeasurable
import ColdStartV13.VisitGaussianV0704Step118DecoderVirtualRead
import ColdStartV13.ModerateDecoderGaussian

namespace ColdStartV13.VisitGaussianV0704Step119DecoderSmoothLaw
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFiniteGaussianLaw
open ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader
open ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags (coordinates)
open ColdStartV13.VisitGaussianV0704Step118DecoderVirtualRead (smoothSeed coordinates_eq)
open ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS (exactExec)
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open ColdStartV13.ModerateDecoderGaussian (smooth)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "Ω" => E×Realization d
local notation "μ" => Measure.prod γ (baseMeasure d)

abbrev Rest (C : Data d) := Fin (N C) ⊕ (Fin ((decRequests C.p d C.q C.L (N C)).length) ⊕ Unit)

private def insertion (C : Data d) : Option (Rest C) ≃ A C where
  toFun
    | none=>.inr (.inr (.inr ()))
    | some (.inl i)=>.inl i
    | some (.inr (.inl j))=>.inr (.inl j)
    | some (.inr (.inr ()))=>.inr (.inr (.inl ()))
  invFun
    | .inl i=>some (.inl i)
    | .inr (.inl j)=>some (.inr (.inl j))
    | .inr (.inr (.inl ()))=>some (.inr (.inr ()))
    | .inr (.inr (.inr ()))=>none
  left_inv := by
    intro x
    cases x with
    | none => rfl
    | some x => rcases x with i|j|⟨⟩ <;> rfl
  right_inv := by rintro (i|j|⟨⟩|⟨⟩) <;> rfl

private def keep (C : Data d) (a : A C→E) : (Rest C→E)×E :=
  (fun j=>a (insertion C (some j)),a (insertion C none))

private def fill (C : Data d) (v : Rest C→E) (e : E) (a : A C) : E :=
  ((insertion C).symm a).elim e v

private theorem keep_law (C : Data d) : MeasurePreserving (keep C)
    (Measure.pi (fun _ : A C=>γ)) ((Measure.pi (fun _ : Rest C=>γ)).prod γ) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : A C=>E) (insertion C)
  let f := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Rest C)=>E)
  have hE : MeasurePreserving e (Measure.pi (fun _ : Option (Rest C)=>γ))
      (Measure.pi (fun _ : A C=>γ)) := measurePreserving_piCongrLeft (fun _ : A C=>γ) (insertion C)
  have hF : MeasurePreserving f.symm ((Measure.pi (fun _ : Rest C=>γ)).prod γ)
      (Measure.pi (fun _ : Option (Rest C)=>γ)) := ⟨f.symm.measurable,Measure.pi_map_piOptionEquivProd (β:=fun _ : Option (Rest C)=>E) (fun _=>γ)⟩
  exact (hF.symm f.symm).comp (hE.symm e)

private theorem fill_zero_measurable (C : Data d) :
    Measurable (fun v : Rest C→E=>fill C v 0) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold fill
  cases (insertion C).symm i with
  | none => exact measurable_const
  | some j => exact measurable_pi_apply j

private theorem terminal_keep (C : Data d) (g : Vec d→Vec d) (X : E) (a : A C→E) :
    terminal C g X (fill C (keep C a).1 0)=terminal C g X a := by
  let b := fill C (keep C a).1 0
  have hr : b (.inr (.inr (.inl ())))=a (.inr (.inr (.inl ()))) := rfl
  have he : entries C b=entries C a := rfl
  have hf : fresh C b=fresh C a := by
    funext p role
    unfold fresh
    split <;> rfl
  change terminal C g X b=terminal C g X a
  unfold terminal
  rw [hr,he,hf]

private theorem same_values (C : Data d) (X : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) :
    terminal C (grad C) X (coordinates C t g₁ g₂ w)=exactExec C X t g₁ g₂ w ∧
    (keep C (coordinates C t g₁ g₂ w)).2=smoothSeed C w := by
  have h := VisitGaussianV0704Step118DecoderVirtualRead.actual C X t g₁ g₂ w
  have hs : (coordinates C t g₁ g₂ w) (.inr (.inr (.inr ())))=smoothSeed C w :=
    congrFun (coordinates_eq C t g₁ g₂ w) _
  refine ⟨?_,hs⟩
  unfold smoothed at h
  rw [hs] at h
  exact add_right_cancel h

/-- The decoder smoothing seed is exactly the original last tag and
is independent of the actual computed comparison-analysis executable
leaf. Independence is from disjoint original primitive tags, not from
a claim about arbitrary functions of a common tape. -/
theorem joint (C : Data d) (X : E) (t : ℕ) (g₁ g₂ : ℝ) :
    HasLaw (fun w : Ω=>(exactExec C X t g₁ g₂ w,smoothSeed C w))
      (((μ).map (exactExec C X t g₁ g₂)).prod γ) μ := by
  let f := fun v : Rest C→E=>terminal C (grad C) X (fill C v 0)
  let P := Measure.pi (fun _ : Rest C=>γ)
  have hg : Measurable (fun x : E=>(toLp 2 (grad C (ofLp x)) : E)) := (grad_lip C).continuous.measurable
  have hf : Measurable f := (VisitGaussianV0704Step117DecoderCommonMeasurable.terminal C (grad C) hg X).comp
    (fill_zero_measurable C)
  have hp : MeasurePreserving (Prod.map f id) (P.prod γ) ((P.map f).prod γ) := by
    refine ⟨hf.prodMap measurable_id,?_⟩
    rw [←Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  have H := (hp.comp (keep_law C)).hasLaw.comp (VisitGaussianV0704Step107DecoderVirtualTags.actual C t g₁ g₂)
  have he : ((Prod.map f id ∘ keep C) ∘ coordinates C t g₁ g₂)=
      (fun w : Ω=>(exactExec C X t g₁ g₂ w,smoothSeed C w)) := by
    funext w
    refine Prod.ext ?_ (same_values C X t g₁ g₂ w).2
    exact (terminal_keep C (grad C) X (coordinates C t g₁ g₂ w)).trans (same_values C X t g₁ g₂ w).1
  rw [he] at H
  let : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have pF : MeasurePreserving (Prod.fst : E×E→E) ((P.map f).prod γ) (P.map f) :=
    measurePreserving_fst
  have hF := pF.hasLaw.comp H
  have hM : (μ).map (exactExec C X t g₁ g₂)=P.map f := hF.map_eq
  rwa [hM]

/-- Real native decoder scaled-coordinate output has exactly the
smoothed virtual executable law used by the TV proof. -/
theorem actual (C : Data d) (X : E) (t : ℕ) (g₁ g₂ : ℝ) :
    (baseMeasure d).map (smoothed C (grad C) X ∘
      VisitGaussianV0704Step98DecoderNativeTags.coordinates C.p d C.q C.L (N C))=
      smooth ((μ).map (exactExec C X t g₁ g₂)) (Precision.ε₀ C.A C.k) := by
  let f := smoothed C (grad C) X
  let P := Measure.pi (fun _ : A C=>γ)
  have hg : Measurable (fun x : E=>(toLp 2 (grad C (ofLp x)) : E)) := (grad_lip C).continuous.measurable
  have hf : Measurable f := VisitGaussianV0704Step117DecoderCommonMeasurable.smoothed C (grad C) hg X
  have hV := (⟨hf.aemeasurable,rfl⟩ : HasLaw f (P.map f) P).comp
    (VisitGaussianV0704Step107DecoderVirtualTags.actual C t g₁ g₂)
  have hN := (⟨hf.aemeasurable,rfl⟩ : HasLaw f (P.map f) P).comp
    (VisitGaussianV0704Step98DecoderNativeTags.actual C.p d C.q C.L (N C))
  rw [hN.map_eq,←hV.map_eq]
  have hEq : f ∘ coordinates C t g₁ g₂=(fun p : E×E=>p.1+(Precision.ε₀ C.A C.k) • p.2) ∘
      (fun w : Ω=>(exactExec C X t g₁ g₂ w,smoothSeed C w)) :=
    funext (VisitGaussianV0704Step118DecoderVirtualRead.actual C X t g₁ g₂)
  have hm : Measurable (fun p : E×E=>p.1+(Precision.ε₀ C.A C.k) • p.2) := by fun_prop
  rw [hEq,←AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (joint C X t g₁ g₂).aemeasurable,
    (joint C X t g₁ g₂).map_eq]
  rfl

end
end ColdStartV13.VisitGaussianV0704Step119DecoderSmoothLaw
#print axioms ColdStartV13.VisitGaussianV0704Step119DecoderSmoothLaw.actual
