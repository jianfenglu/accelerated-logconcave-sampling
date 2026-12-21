import ColdStartV13.VisitTranslatedPolyIntegral
namespace ColdStartV13.VisitJetPolyPrice
open Set
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitTranslatedPolyIntegral
noncomputable section
set_option maxHeartbeats 600000
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Grows {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (f : A→B) : Prop :=
  Poly (fun x=>‖f x‖)
structure Jet (f : E→F) : Prop where
  smooth : ContDiff ℝ 1 f
  val : Grows f
  grad : Grows (fderiv ℝ f)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mono {f : E→F} {g : E→ℝ} (hg : Poly g) (h : ∀ x,‖f x‖≤g x) : Grows f := by
  obtain ⟨C,hC,n,H⟩ := hg
  exact ⟨C,hC,n,fun x => by simpa using (h x).trans ((le_abs_self _).trans (H x))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem bounded {f : E→F} (C : ℝ) (hC : 0≤C) (h : ∀ x,‖f x‖≤C) : Grows f := by
  refine ⟨C,hC,0,?_⟩
  intro x; simpa using h x

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
omit [NormedSpace ℝ G] in
theorem grow_comp_lip {h : F→G} {f : E→F} (hh : Grows h) {L : NNReal} (hf : LipschitzWith L f) : Grows (h ∘ f) := by
  obtain ⟨C,hC,k,hH⟩ := hh
  have hL (x : E) : ‖f x‖≤‖f 0‖+L*‖x‖ := by
    have e := hf.dist_le_mul x 0
    rw [dist_zero_right,dist_eq_norm] at e
    calc
      _ = ‖f x - f 0+f 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  let B := 1+‖f 0‖+(L:ℝ)
  refine ⟨C*B^k,by dsimp [B]; positivity,k,?_⟩
  intro x
  have h' : 1+‖f x‖ ≤ B*(1+‖x‖) := by dsimp [B]; nlinarith [hL x,mul_nonneg (norm_nonneg (f 0)) (norm_nonneg x),norm_nonneg x,norm_nonneg (f 0),L.coe_nonneg]
  calc
    ‖‖(h ∘ f) x‖‖ ≤ C*(1+‖f x‖)^k := hH _
    _ ≤ C*(B*(1+‖x‖))^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' k) hC
    _ = _ := by rw [mul_pow]; ring

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem grows_lip {f : E→F} {L : NNReal} (hf : LipschitzWith L f) : Grows f := by
  have h : Grows (_root_.id : F→F) := ⟨1,zero_le_one,1,fun x => by simp⟩
  exact grow_comp_lip (h:=_root_.id) (f:=f) h hf

namespace Jet
theorem of_bounded (f : E→F) (h : ContDiff ℝ 1 f) (C B : NNReal) (hc : ∀ x,‖f x‖ ≤ C)
    (hb : ∀ x,‖fderiv ℝ f x‖ ≤ B) : Jet f :=
  ⟨h,bounded _ C.coe_nonneg hc,bounded _ B.coe_nonneg hb⟩

theorem comp_lip {f : E→F} {h : F→G} (hg : Jet h) {L : NNReal} (hf : LipschitzWith L f) (hs : ContDiff ℝ 1 f) :
    Jet (h ∘ f) := by
  refine ⟨hg.smooth.comp hs,grow_comp_lip hg.val hf,?_⟩
  have ha : Grows (fderiv ℝ h ∘ f) := grow_comp_lip hg.grad hf
  have hb : Poly (fun _ : E=> (L:ℝ)) := ⟨L,L.coe_nonneg,0,fun x=>by simp⟩
  apply mono (ha.mul hb)
  intro x
  rw [fderiv_comp _ (hg.smooth.differentiable_one _) (hs.differentiable_one _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((hs.differentiable_one x).hasFDerivAt.le_of_lipschitz hf) (norm_nonneg _))

theorem apply {a : E→F→L[ℝ]G} {b : E→F} (ha : Jet a) (hb : Jet b) :
    Jet (fun x => a x (b x)) := by
  refine ⟨ha.smooth.clm_apply hb.smooth,mono (ha.val.mul hb.val) (fun x => (a x).le_opNorm (b x)),?_⟩
  apply mono (poly_add (ha.val.mul hb.grad) (ha.grad.mul hb.val))
  intro x
  rw [((ha.smooth.differentiable_one x).hasFDerivAt.clm_apply (hb.smooth.differentiable_one x).hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) ?_)
  exact ((fderiv ℝ a x).flip.le_opNorm (b x)).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])

theorem linear_after (T : F→L[ℝ]G) {f : E→F} (h : Jet f) : Jet (T ∘ f) := by
  have hc : Poly (fun _ : E => ‖T‖) := ⟨‖T‖,norm_nonneg _,0,fun _=>by simp⟩
  refine ⟨T.contDiff.comp h.smooth,mono (hc.mul h.val) (fun x => T.le_opNorm (f x)),?_⟩
  apply mono (hc.mul h.grad)
  intro x
  rw [fderiv_comp _ T.differentiableAt (h.smooth.differentiable_one _),T.fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem dir_poly {f : E→ℝ} (h : Jet f) (u : E) : Poly (dir f u) := by
  obtain ⟨C,hC,k,hF⟩ := h.grad
  refine ⟨C*‖u‖,mul_nonneg hC (norm_nonneg _),k,fun x=>?_⟩
  have e : ‖fderiv ℝ f x‖ ≤ C*(1+‖x‖)^k := by simpa using hF x
  exact ((fderiv ℝ f x).le_opNorm u).trans ((mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_eq (by ring))
end Jet
end
end ColdStartV13.VisitJetPolyPrice
#print axioms ColdStartV13.VisitJetPolyPrice.Jet.apply
