import ColdStartV13.VisitNativeTraceReinsertion
import ColdStartV13.VisitActualFixedNativeThird
namespace ColdStartV13.VisitSpareTranslation
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
noncomputable section
set_option maxHeartbeats 750000
theorem chart_atom {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup) (e : Tape (Space d) n≃Tape (Space d) n)
    (k : Fin m) (hk : k∉r.rows) (x : Space d×ArraySpace m d) (y : Space d) :
    chart r hr e (x+atom k y)=chart r hr e x+atom k y := by
  change write r (x+atom k y) (e (r.pack (x+atom k y)))=write r x (e (r.pack x))+atom k y
  simp only [map_add,pack_atom_zero r k hk,add_zero,write]
  abel
theorem inverse_atom {E : Type*} [Add E] (C : E≃E) (z : E) (h : ∀x,C (x+z)=C x+z) :
    ∀x,C.symm (x+z)=C.symm x+z := by
  intro x
  apply C.injective
  rw [C.apply_symm_apply,h,C.apply_symm_apply]
theorem derivative_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→E) (hf : Differentiable ℝ f) (z : E) (h : ∀x,f (x+z)=f x+z) (x : E) :
    fderiv ℝ f (x+z)=fderiv ℝ f x := by
  have h₁ := (hf (x+z)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const z)
  have h₂ := (hf x).hasFDerivAt.add_const z
  change HasFDerivAt (f ∘ (fun x=>x+z)) ((fderiv ℝ f (x+z)).comp (ContinuousLinearMap.id ℝ E)) x at h₁
  rw [show f ∘ (fun x=>x+z)=(fun x=>f x+z) from funext h,ContinuousLinearMap.comp_id] at h₁
  exact h₁.unique h₂
theorem directional_atom {m d : ℕ} (C : (Space d×ArraySpace m d)≃(Space d×ArraySpace m d))
    (hC : Differentiable ℝ C) (k : Fin m) (h : ∀ x y,C (x+atom k y)=C x+atom k y)
    (x : Space d×ArraySpace m d) (v : Space d) :
    fderiv ℝ C x (atom k v)=atom k v := by
  have hin : HasDerivAt (fun t : ℝ=>x+t • atom k v) (atom k v) (0:ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (atom k v)).const_add x
  have hd : HasFDerivAt C (fderiv ℝ C x) (x+(0:ℝ) • atom k v) := by simpa only [zero_smul,add_zero] using (hC x).hasFDerivAt
  have H := hd.comp_hasDerivAt (0:ℝ) hin
  have E : (fun t : ℝ=>C (x+t • atom k v))=(fun t=>C x+t • atom k v) := by
    funext t; rw [← map_smul,h,map_smul]
  have h' : HasDerivAt (fun t : ℝ=>C x+t • atom k v) (atom k v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (atom k v)).const_add (C x)
  change HasDerivAt (fun t : ℝ=>C (x+t • atom k v)) _ _ at H
  rw [E] at H
  exact H.unique h'
end
end ColdStartV13.VisitSpareTranslation
#print axioms ColdStartV13.VisitSpareTranslation.chart_atom
#print axioms ColdStartV13.VisitSpareTranslation.directional_atom
