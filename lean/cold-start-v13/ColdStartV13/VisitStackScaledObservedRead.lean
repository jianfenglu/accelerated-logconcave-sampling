import ColdStartV13.VisitStackScheduleNativeProbe
import ColdStartV13.VisitStackNativeFibreChart
import ColdStartV13.VisitStackFixedReadJet

namespace ColdStartV13.VisitStackScaledObservedRead
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackFixedReadJet ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitStackScheduledRoutedBudget ColdStartV13.VisitStackDisplacement
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}
local notation "A" => Array E n

def scalePair (R : Radii n) : (E×A)≃L[ℝ](E×A) := by
  let K := ContinuousLinearMap.fst ℝ E A
  let F := ContinuousLinearMap.snd ℝ E A
  let M : (E×A)→L[ℝ](E×A) := K.prod ((forward R).comp F)
  let N : (E×A)→L[ℝ](E×A) := K.prod ((VisitStackArrayScale.inverse R).comp F)
  refine ContinuousLinearEquiv.equivOfInverse M N ?_ ?_
  · intro x
    exact Prod.ext rfl (backward_forward R x.2)
  · intro x
    exact Prod.ext rfl (forward_backward R x.2)

theorem unpack_scale (R : Radii n) (x : Tape E n) :
    unpack (scaleTape R x)=forward R (unpack x) := by
  induction R with
  | root => rfl
  | append R r hr ih =>
    change (unpack (scaleTape R x.1),r • x.2)=(forward R (unpack x.1),r • x.2)
    rw [ih]

theorem observed_conjugate (R : Radii n) (P : Program E n) (z : E×A) :
    observedArray (scaled R P) (scalePair R z)=forward R (observedArray P z) := by
  change unpack (chart (scaled R P) (pack z.1 (forward R z.2)))=forward R (unpack (chart P (pack z.1 z.2)))
  rw [pack_forward,(center_and_chart_conjugate R P).2,unpack_scale]

theorem inverse_lip_of_displacement {S : Type*} [NormedAddCommGroup S]
    (e : S≃S) {T : NNReal} (hT : (T:ℝ)≤1/2)
    (h : LipschitzWith T (fun y : S=>e y-y)) :
    LipschitzWith 2 e.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have hDel := h.norm_sub_le (e.symm x) (e.symm y)
  rw [e.apply_symm_apply,e.apply_symm_apply] at hDel
  have he : e.symm x-e.symm y = (x-y)-((x-e.symm x)-(y-e.symm y)) := by abel
  have h₁ : ‖e.symm x-e.symm y‖≤‖x-y‖+T*‖e.symm x-e.symm y‖ := by
    calc
      _ = ‖(x-y)-((x-e.symm x)-(y-e.symm y))‖ := congrArg norm he
      _ ≤ ‖x-y‖+‖(x-e.symm x)-(y-e.symm y)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (le_refl _) hDel
  have h₂ := mul_le_mul_of_nonneg_right hT (norm_nonneg (e.symm x-e.symm y))
  change ‖e.symm x-e.symm y‖≤2*‖x-y‖
  linarith

theorem split_chart_first (P : Program E n) (x : E) (a : A) :
    (splitCLM n (chart P (pack x a))).1=x := by
  induction P with
  | root r f => rfl
  | block P a₀ b₀ f ih => exact ih a.1

theorem generic_position_route_norm (P : Program E n) (h : weightsOk P) :
    ‖Lx P‖≤2+2*(n:ℝ) ∧ ‖La P‖≤2+2*(n:ℝ) := by
  constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ (by positivity) <;> intro v
  · change ‖allReads P (v,0,0)‖≤_
    have h₀ := inputs_bound P h v 0 0
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg v),max_self] using h₀
  · change ‖allReads P (0,v,0)‖≤_
    have h₀ := inputs_bound P h 0 v 0
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v),max_eq_left (norm_nonneg v)] using h₀

/-- The scaled position/observed-array input has the exact
chronological read and bounded derivative without an inverse
minimum-radius or an ambient spatial dimension penalty. -/
theorem scheduled_read {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) (R : Radii n) (P : Program E n) (hFib : KnownFibres P)
    (hw : weightsOk (scaled R P)) (hb : smallBlocks (rowPrice B K hK) (scaled R P)) :
    ∃ e : E×A≃E×A,
      (∀ z,(e z).1=z.1 ∧ (e z).2=observedArray (scaled R P) z) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      ∀ z,
        let f := fun y : E×A => readInputs (scaled R P) y.1 (e.symm y).2 y.2
        ‖fderiv ℝ f z‖≤4*(2+2*(n:ℝ)) := by
  obtain ⟨c,hx,hy,hc,hci⟩ := native_equiv P hFib
  let D := scalePair (E:=E) R
  let e := (D.symm.toEquiv.trans c).trans D.toEquiv
  have hd (z : E×A) : (e z).1=z.1 ∧ (e z).2=observedArray (scaled R P) z := by
    change (c (D.symm z)).1=z.1 ∧ forward R (c (D.symm z)).2=observedArray (scaled R P) z
    refine ⟨hx _,?_⟩
    rw [hy,←observed_conjugate]
    exact congrArg (observedArray (scaled R P)) (D.apply_symm_apply z)
  have h₃ : ContDiff ℝ 3 e := D.contDiff.comp (hc.comp D.symm.contDiff)
  have h₃i : ContDiff ℝ 3 e.symm := D.contDiff.comp (hci.comp D.symm.contDiff)
  refine ⟨e,hd,h₃,h₃i,?_⟩
  intro z f
  let P₀ := scaled R P
  let b := rowPrice B K hK
  have hBgt : (b:ℝ)*(2*(2+2*(K:ℝ)))≤1/4 := (actual_budget hB hK hdy hCut hn).2.1
  have hPrice : b*(2*(2+2*(K:NNReal)))≤1/4 := by exact_mod_cast hBgt
  have hb4 : b≤(1/4:NNReal) := by
    have hl : (1:ℝ)≤2*(2+2*(K:ℝ)) := by linarith [show 0≤(K:ℝ) by positivity]
    exact NNReal.coe_le_coe.mp ((le_mul_of_one_le_right b.coe_nonneg hl).trans hBgt)
  have hpl := uniform_prefix P₀ hn hw hb (NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤1))
    hb4 hPrice
  let M := packCLM (E:=E) n
  let N := splitCLM (E:=E) n
  have hM : LipschitzWith 1 M := M.lipschitzWith.weaken (NNReal.coe_le_coe.mp (packCLM_norm_le n))
  have hN : LipschitzWith 1 N := N.lipschitzWith.weaken (NNReal.coe_le_coe.mp (splitCLM_norm_le n))
  have hED : (fun y : E×A=>e y-y)=N ∘ displacement (chart P₀) ∘ M := by
    funext y
    change e y-y = N (displacement (chart P₀) (packCLM n y))
    rw [packCLM_apply,displacement,map_sub]
    have hpack : N (pack y.1 y.2)=y := split_pack n y.1 y.2
    rw [hpack]
    congr 1
    apply Prod.ext
    · rw [(hd y).1]
      exact (split_chart_first P₀ y.1 y.2).symm
    · exact ((hd y).2).trans (split_second _ _).symm
  have hE : LipschitzWith (1/4:NNReal) (fun y : E×A=>e y-y) := by
    rw [hED]
    simpa only [one_mul,mul_one] using hN.comp (hpl.comp hM)
  have hI := inverse_lip_of_displacement e (by norm_num) hE
  have hPos := generic_position_route_norm P₀ hw
  have hObs := (routes_norm P₀ hw).1
  let c₀ : NNReal := 2+2*(n:NNReal)
  have hX : LipschitzWith c₀ (Lx P₀) := (Lx P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hPos.1)
  have hA : LipschitzWith c₀ (La P₀) := (La P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hPos.2)
  have hO : LipschitzWith c₀ (Lb P₀) := (Lb P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hObs)
  have hF : f=(fun y : E×A=>Lx P₀ y.1+La P₀ (e.symm y).2+Lb P₀ y.2) :=
    funext fun y=>routed_exact P₀ y.1 (e.symm y).2 y.2
  rw [hF]
  have hl := ((hX.comp (LipschitzWith.prod_fst (α:=E) (β:=A))).add
    (hA.comp ((LipschitzWith.prod_snd (α:=E) (β:=A)).comp hI))).add
    (hO.comp (LipschitzWith.prod_snd (α:=E) (β:=A)))
  have ht := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) hl
  have hNum : ((c₀*1+c₀*(1*2)+c₀*1:NNReal):ℝ)=4*(2+2*(n:ℝ)) := by
    simp [c₀]
    ring
  change ‖fderiv ℝ (fun y : E×A=>Lx P₀ y.1+La P₀ (e.symm y).2+Lb P₀ y.2) z‖≤
    ((c₀*1+c₀*(1*2)+c₀*1:NNReal):ℝ) at ht
  exact ht.trans_eq hNum

#print axioms observed_conjugate
#print axioms scheduled_read
end
end ColdStartV13.VisitStackScaledObservedRead
