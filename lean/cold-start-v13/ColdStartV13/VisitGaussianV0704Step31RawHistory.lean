import ColdStartV13.VisitGaussianV0704Step29AncestorRequests
import ColdStartV13.VisitGaussianPhysicalCacheCylinder
import ColdStartV13.VisitGaussianOffTreeNativeCylinder
import ColdStartV13.VisitGaussianOffTreeFiniteReplay

open private ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows
  from ColdStartV13.VisitGaussianOffTreeNativeCylinder
namespace ColdStartV13.VisitGaussianV0704Step31RawHistory
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "FSlot" => ColdStartV13.VisitGaussianOffTreeFiniteReplay.Slot

abbrev Cache (C : Data d) := ArraySpace (actualCount C.p (C.k/2)) d

def historyLaw (C : Data d) (P : E) (g₁ g₂ : ℝ) (past : List (Slot C.p)) :
    Measure (Cache C×(Fin past.length→E)) :=
  (((stdGaussian (Cache C)).map (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P)).prod
    (Measure.pi fun _ : Fin past.length=>γ))

def entry (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) (past : List (Slot C.p))
    (w : Realization d) : Cache C×(Fin past.length→E) :=
  (conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ (ofLp P) w,
    fun j=>toLp 2 (((VisitGaussianSupply.source w).step C.p t).fresh
      (past.get j).1 (past.get j).2))

def current (C : Data d) (k t : ℕ) (cfg : Config C.p d)
    (w : Realization d) (i : FSlot C k cfg) : E :=
  let request := (nativeSupport C k cfg).get i
  toLp 2 (((VisitGaussianSupply.source w).step C.p t).fresh request.1 request.2)

set_option maxHeartbeats 350000 in
/-- The original conditioned cache, paid ancestor labels and current
private subtree, all from the literal tagged source. Chronological
replay is unnecessary here: it consumes this raw product below. -/
theorem actual (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    {b k : ℕ} {cfg : Config C.p d} (R : Ready C b k cfg)
    (past : List (Slot C.p)) (H : Ownership C k cfg past) :
    HasLaw (fun w=>(entry C P t g₁ g₂ past w,current C k t cfg w))
      ((historyLaw C P g₁ g₂ past).prod (Measure.pi fun _ : FSlot C k cfg=>γ))
      (baseMeasure d) := by
  let U := Fin past.length
  let V := FSlot C k cfg
  let T := U⊕V
  let D := nativeSupport C k cfg
  let tag : T→Slot C.p := Sum.elim past.get D.get
  have hd : D.Nodup := requests_nodup C R (fun _=>0) (fun _ _=>0)
  have hTag : Function.Injective tag := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (H.distinct.injective_get h)
    · have e : past.get i=D.get j := h
      exact False.elim ((List.disjoint_left.mp H.separated) (List.get_mem past i)
        (e.symm ▸ List.get_mem D j))
    · have e : D.get i=past.get j := h
      exact False.elim ((List.disjoint_left.mp H.separated) (List.get_mem past j)
        (e ▸ List.get_mem D i))
    · exact congrArg Sum.inr (hd.injective_get h)
  let S := fun i : T×Fin d=>(tag i.1,i.2)
  have hS : Function.Injective S := by
    intro a b h
    have h1 : tag a.1=tag b.1 := congrArg (fun z : Slot C.p×Fin d=>z.1) h
    have h2 : a.2=b.2 := congrArg (fun z : Slot C.p×Fin d=>z.2) h
    exact Prod.ext (hTag h1) h2
  let J:=lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  let cacheμ := (stdGaussian (Cache C)).map (replaceProjection J P)
  have hm : Measurable (replaceProjection J P) := by unfold replaceProjection;fun_prop
  let : IsProbabilityMeasure cacheμ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let ν := Measure.pi (fun _ : T×Fin d=>gaussianReal 0 1)
  let μT := Measure.pi (fun _ : T=>γ)
  let μU := Measure.pi (fun _ : U=>γ)
  let μV := Measure.pi (fun _ : V=>γ)
  let f := fun z : T×Fin d→ℝ=>fun i : T=>(toLp 2 (fun j=>z (i,j)):E)
  have hf : MeasurePreserving f ν μT := by
    have hfm : Measurable f := by
      apply measurable_pi_iff.mpr
      intro i
      exact (by fun_prop : Measurable (toLp 2 : Vec d→E)).comp
        (measurable_pi_iff.mpr (fun j=>measurable_pi_apply (i,j)))
    exact ⟨hfm,ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows⟩
  have hs := measurePreserving_sumPiEquivProdPi (fun _ : T=>γ)
  let hs' := (MeasurePreserving.id cacheμ).prod (hs.comp hf)
  have hr := (measurePreserving_prodAssoc cacheμ μU μV).symm MeasurableEquiv.prodAssoc
  let decode : Cache C×(T×Fin d→ℝ)→(Cache C×(U→E))×(V→E) :=
    fun z=>((z.1,fun i=>f z.2 (.inl i)),fun i=>f z.2 (.inr i))
  have hDecode : MeasurePreserving decode (cacheμ.prod ν) ((cacheμ.prod μU).prod μV) :=
    hr.comp hs'
  let raw : Realization d→Cache C×(T×Fin d→ℝ) := fun w=>
    (conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ (ofLp P) w,
      fun i=>((VisitGaussianSupply.source w).step C.p t).fresh (S i).1.1 (S i).1.2 (S i).2)
  have hRaw : HasLaw raw (cacheμ.prod ν) (baseMeasure d) := by
    simpa only [raw,cacheμ,J,ν,WithLp.toLp_ofLp] using
      VisitGaussianPhysicalCacheCylinder.actual (C.k/2) t g₁ g₂ (ofLp P) S hS
  have hEval : decode ∘ raw =
      (fun w=>(entry C P t g₁ g₂ past w,current C k t cfg w)) := by
    funext w
    rfl
  have hLaw := hDecode.hasLaw.comp hRaw
  rw [hEval] at hLaw
  exact hLaw

end
end ColdStartV13.VisitGaussianV0704Step31RawHistory
#print axioms ColdStartV13.VisitGaussianV0704Step31RawHistory.actual
