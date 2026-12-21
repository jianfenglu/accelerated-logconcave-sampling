import ColdStartV13.V13SignedAngularFiberContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ColdStartV13.V13SignedAngularIntervalDivergence
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.SignedAngularFiberContinuity ColdStartV13.SignedAngularIntervalDivergence
namespace ColdStartV13.SignedAngularFiberJets
noncomputable section

universe u
variable {A:Type*} {X:Type u} [TopologicalSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Joint continuity of every fiber derivative through order n.
The path parameter need not be differentiable at a leg junction. -/
def FiberCN : {Y:Type u} → [NormedAddCommGroup Y] → [NormedSpace ℝ Y]→ℕ→(A→X→Y)→Prop
  | _, _, _, 0, F => Continuous (fun p:A×X=>F p.1 p.2)
  | _, _, _, k+1, F => FiberCN 0 F ∧ (∀a,Differentiable ℝ (F a)) ∧
      FiberCN k (fun a x=>fderiv ℝ (F a) x)

variable {Y Z:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem fiber_zero_iff (F:A→X→Y) :
    FiberCN 0 F ↔ Continuous (fun p:A×X=>F p.1 p.2):=by
  simp [FiberCN]

theorem fiber_succ_iff (k:ℕ) (F:A→X→Y) :
    FiberCN (k+1) F ↔ Continuous (fun p:A×X=>F p.1 p.2) ∧
      (∀a,Differentiable ℝ (F a)) ∧ FiberCN k (fun a x=>fderiv ℝ (F a) x):=by
  rw [FiberCN,fiber_zero_iff]

theorem FiberCN.continuous (k:ℕ) {F:A→X→Y} (h: FiberCN k F) :
    Continuous (fun p:A×X=>F p.1 p.2):=by
  cases k with
  | zero=>exact (fiber_zero_iff F).mp h
  | succ k=>exact ((fiber_succ_iff k F).mp h).1

theorem FiberCN.toFiberC1 (k:ℕ) {F:A→X→Y} (h: FiberCN (k+1) F) :
    FiberC1 F:=by
  obtain ⟨h₀,hD,h₁⟩:=(fiber_succ_iff k F).mp h
  exact ⟨h₀,hD,FiberCN.continuous k h₁⟩

theorem FiberCN.post (k:ℕ) {F:A→X→Y} (h: FiberCN k F) (L:Y→L[ℝ]Z) :
    FiberCN k (fun a x=>L (F a x)):=by
  induction k generalizing Y Z with
  | zero=>
    exact (fiber_zero_iff _).mpr (L.continuous.comp ((fiber_zero_iff F).mp h))
  | succ k ih=>
    obtain ⟨h₀,hD,h₁⟩:=(fiber_succ_iff k F).mp h
    refine (fiber_succ_iff k _).mpr ⟨L.continuous.comp h₀,fun a=>L.differentiable.comp (hD a),?_⟩
    have he:(fun a x=>fderiv ℝ (fun x=>L (F a x)) x) =
        (fun a x=>L.comp (fderiv ℝ (F a) x)):=by
      funext a x
      exact (L.hasFDerivAt.comp x ((hD a x).hasFDerivAt)).fderiv
    rw [he]
    let G : (X→L[ℝ]Y)→L[ℝ](X→L[ℝ]Z) := ContinuousLinearMap.compL ℝ X Y Z L
    exact ih h₁ G

theorem FiberCN.reparam {B:Type*} [TopologicalSpace B] (k:ℕ) {F:A→X→Y}
    (h:FiberCN k F) (t:B→A) (ht:Continuous t) :
    FiberCN k (fun u x=>F (t u) x):=by
  induction k generalizing Y with
  | zero =>
    exact (fiber_zero_iff _).mpr (((fiber_zero_iff F).mp h).comp
      ((ht.comp continuous_fst).prodMk continuous_snd))
  | succ k ih=>
    obtain ⟨h₀,hD,h₁⟩:=(fiber_succ_iff k F).mp h
    exact (fiber_succ_iff k _).mpr ⟨h₀.comp
      ((ht.comp continuous_fst).prodMk continuous_snd),fun u=>hD (t u),ih h₁⟩

theorem FiberCN.interval_contDiff [ProperSpace X] [CompleteSpace Y]
    (n:ℕ) (F:ℝ→X→Y) (h:FiberCN n F) (l b:ℝ):
    ContDiff ℝ n (fun p=>∫t in l..b,F t p):=by
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    have hc:Continuous (fun p:ℝ×X=>F p.1 p.2):=(fiber_zero_iff F).mp h
    have h':Continuous (fun p:X×ℝ=>F p.2 p.1):=hc.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun x t=>F t x) h' l b
  | succ n ih =>
    obtain ⟨h₀,hD,h₁⟩:=(fiber_succ_iff n F).mp h
    have hd (p:X):HasFDerivAt (fun q=>∫t in l..b,F t q)
        (∫t in l..b,fderiv ℝ (F t) p) p:=
      c1_interval F h₀ (FiberCN.continuous n h₁) hD p
    have hf: (fderiv ℝ (fun q=>∫t in l..b,F t q))=
        (fun p=>∫t in l..b,fderiv ℝ (F t) p):=funext fun p=>(hd p).fderiv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p=>(hd p).differentiableAt,by simp,?_⟩
    rw [hf]
    exact ih _ h₁

end
end ColdStartV13.SignedAngularFiberJets
#print axioms ColdStartV13.SignedAngularFiberJets.FiberCN.interval_contDiff

