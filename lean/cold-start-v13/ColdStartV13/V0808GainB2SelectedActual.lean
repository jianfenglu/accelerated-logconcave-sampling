import ColdStartV13.V0808GainB2FeedbackBill
import ColdStartV13.V0808GainB2PureBill
import ColdStartV13.V0808GainB2SelectedHSReceiver
import ColdStartV13.VisitStackDiscreteCurvatureUnique
import ColdStartV13.VisitStackScheduledRoutedBudget
import ColdStartV13.VisitStackWholeNativeW

/-! The native fixed-array read slope using the supplied actual fitted chart.
Only conjugacy by its literal chronological radius and the published
scheduled numerical cap enter. No additional native-fibre constructor. -/
namespace ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackRoutedSmall ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.V0808GainB2SelectedScheduledRead (native native_readout observed_scale)
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 730000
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

/-- The one physical per-block budget used by the native scheduled constructor. -/
def budget (B K : ℕ) (hK : 16≤K) : NNReal :=
  ⟨3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K, by
    have hq : 0<Precision.q B K := Precision.q_pos (by omega)
    have ha : 0<Precision.a B K := Precision.a_pos (by omega)
    positivity⟩

variable {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem actual {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) (R : Radii n) (P : Program X n)
    (e₀ : Tape X n≃Tape X n) (he₀ : ∀v,e₀ v=VisitStackScaledPath.chart P v)
    (hI : ContDiff ℝ 3 e₀.symm) (hw : weightsOk (scaled R P))
    (hb : smallBlocks (budget B K hK) (scaled R P)) :
    ∃ e : X×Array X n≃X×Array X n,
      (∀ z,(e z).1=z.1 ∧ (e z).2=observedArray (scaled R P) z) ∧
      Differentiable ℝ e.symm ∧
      ∀ z, ‖fderiv ℝ (fun y : X×Array X n=>
        readInputs (scaled R P) y.1 (e.symm y).2 y.2) z‖≤4*(2+2*(n:ℝ)) := by
  let C := native e₀
  let D := scalePair (E:=X) R
  let e := (D.symm.toEquiv.trans C).trans D.toEquiv
  have hD (z : X×Array X n) : D z=(z.1,forward R z.2) := rfl
  have hPos (z : X×Array X n) : (D.symm z).1=z.1 := rfl
  have hd (z : X×Array X n) : (e z).1=z.1 ∧ (e z).2=observedArray (scaled R P) z := by
    change (C (D.symm z)).1=z.1 ∧
      forward R (C (D.symm z)).2=observedArray (scaled R P) z
    rw [show C (D.symm z)=((D.symm z).1,observedArray P (D.symm z)) from
      native_readout P e₀ he₀ (D.symm z).1 (D.symm z).2]
    refine ⟨hPos z,?_⟩
    rw [←observed_scale,←hD,D.apply_symm_apply]
  have hci : ContDiff ℝ 3 C.symm := by
    let τ := tapeIso (E:=X) n
    change ContDiff ℝ 3 (⇑τ.symm ∘ (⇑e₀.symm ∘ ⇑τ))
    exact τ.symm.contDiff.comp (hI.comp τ.contDiff)
  have h₃i : ContDiff ℝ 3 e.symm := D.contDiff.comp (hci.comp D.symm.contDiff)
  refine ⟨e,hd,h₃i.differentiable (by norm_num),?_⟩
  intro z
  let f := fun y : X×Array X n=>readInputs (scaled R P) y.1 (e.symm y).2 y.2
  change ‖fderiv ℝ f z‖≤_
  let P₀ := scaled R P
  let b := budget B K hK
  have hBgt : (b:ℝ)*(2*(2+2*(K:ℝ)))≤1/4 := (actual_budget hB hK hdy hCut hn).2.1
  have hPrice : b*(2*(2+2*(K:NNReal)))≤1/4 := by exact_mod_cast hBgt
  have hb4 : b≤(1/4:NNReal) := by
    have hl : (1:ℝ)≤2*(2+2*(K:ℝ)) := by linarith [show 0≤(K:ℝ) by positivity]
    exact NNReal.coe_le_coe.mp ((le_mul_of_one_le_right b.coe_nonneg hl).trans hBgt)
  have hT : (1/4:NNReal)≤1 :=
    NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤((1:NNReal):ℝ))
  have hpl := uniform_prefix P₀ hn hw hb hT hb4 hPrice
  let M := packCLM (E:=X) n
  let N := splitCLM (E:=X) n
  have hM : LipschitzWith 1 M := M.lipschitzWith.weaken (NNReal.coe_le_coe.mp (packCLM_norm_le n))
  have hN : LipschitzWith 1 N := N.lipschitzWith.weaken (NNReal.coe_le_coe.mp (splitCLM_norm_le n))
  have hED : (fun y : X×Array X n=>e y-y)=N ∘ displacement (chart P₀) ∘ M := by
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
  have hE : LipschitzWith (1/4:NNReal) (fun y : X×Array X n=>e y-y) := by
    rw [hED]
    simpa only [one_mul,mul_one] using hN.comp (hpl.comp hM)
  have hI := inverse_lip_of_displacement e (by norm_num) hE
  have hPos := generic_position_route_norm P₀ hw
  have hObs := (routes_norm P₀ hw).1
  let c₀ : NNReal := 2+2*(n:NNReal)
  have hX : LipschitzWith c₀ (Lx P₀) := (Lx P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hPos.1)
  have hA : LipschitzWith c₀ (La P₀) := (La P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hPos.2)
  have hO : LipschitzWith c₀ (Lb P₀) := (Lb P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hObs)
  have hF : f=(fun y : X×Array X n=>Lx P₀ y.1+La P₀ (e.symm y).2+Lb P₀ y.2) :=
    funext fun y=>routed_exact P₀ y.1 (e.symm y).2 y.2
  rw [hF]
  have hl := ((hX.comp (LipschitzWith.prod_fst (α:=X) (β:=Array X n))).add
    (hA.comp ((LipschitzWith.prod_snd (α:=X) (β:=Array X n)).comp hI))).add
    (hO.comp (LipschitzWith.prod_snd (α:=X) (β:=Array X n)))
  have ht := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) hl
  have hNum : ((c₀*1+c₀*(1*2)+c₀*1:NNReal):ℝ)=4*(2+2*(n:ℝ)) := by
    simp [c₀]
    ring
  change ‖fderiv ℝ (fun y : X×Array X n=>Lx P₀ y.1+La P₀ (e.symm y).2+Lb P₀ y.2) z‖≤
    ((c₀*1+c₀*(1*2)+c₀*1:NNReal):ℝ) at ht
  exact ht.trans_eq hNum


#assert_standard_axioms ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope.actual
end
end ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope

/-! B2: exact selected radius-weighted HS from the two primitive tested
Hessian bills. The actual native W value pays the propagated ancestor
test; there is no new W premise. The primitive bills remain explicitly
separate until their named proof is available in the selected closure. -/
namespace ColdStartV13.V0808GainB2SelectedActual
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackArrayRows (fromRows)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.VisitStackWholeNativeW ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackDiscreteCurvatureUnique
open ColdStartV13.VisitStackScalarRouting ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackRoutedSmall ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackTapeIso ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitPhysicalDiagonalMark ColdStartV13.ComparisonPhysicalDraws
open scoped ContDiff NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {d m n : ℕ}
local notation "X" => V (Fin d)
local notation "A" => Array X n
local notation "Y" => ArraySpace m d

def firstC (q a : ℝ) (n : ℕ) : ℝ :=
  24*(2*(n:ℝ)+1)*(priceC q)^2*a*(2+2*(n:ℝ))^2

def secondC (q a : ℝ) (n card : ℕ) : ℝ :=
  8*(2*(n:ℝ)+1)*
    (54*(priceC q)^2*a*(2+2*(n:ℝ))^2+
      162*(priceC q*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n)

/-- Same spatial-basis pure position Hessian, with one literal
scalar-routed column and the same discrete physical H. -/
def PureBill (q a : ℝ) (R : Radii n) (P : Program X n) (H : Reads X n→X→ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ X)
    (ψ : X→Reads X n) (x : X), DifferentiableAt ℝ ψ x →
      ∀ (z : X) (c : Reads ℝ n),
        let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) (colReads c z)) x
        hsSq ε ((flatten (d:=d)).comp ((forward R).comp D))≤
          54*(priceC q)^2*a*‖fderiv ℝ ψ x‖^2*‖c‖^2*H (ψ x) z

/-- Same radius-weighted primitive Hessian on the true observed-ancestor
range. The original root vanishes on this range, so the displayed count
is n, not n+1. -/
def FeedbackBill (q a : ℝ) (card : ℕ) (R : Radii n) (P : Program X n) : Prop :=
  ∀ {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ X)
    (ψ : X→Reads X n) (x : X), DifferentiableAt ℝ ψ x →
      ∀ (v₀ : A),
        let w := Lb (scaled R P) (forward R v₀)
        let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) w) x
        hsSq ε ((flatten (d:=d)).comp ((forward R).comp D))≤
          162*(priceC q*a)^2*(card:ℝ)*(n:ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2

theorem native_hs {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program X n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    {T : NNReal} (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : mixedBlocks T R P) (cap : (T:ℝ)*(2+2*(n:ℝ))≤1/4)
    (H : Reads X n→X→ℝ)
    (hH : DiscreteH (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (gibbs (scaledPotential U (Precision.a B K))) R H)
    (hPos : ∀ w z,0≤H w z)
    (hSecond : PureBill (Precision.q B K) (Precision.a B K) R P H)
    (hRough : FeedbackBill (Precision.q B K) (Precision.a B K)
      (Fintype.card (Cube (s*B))) R P)
    {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ X)
    (α : X→A) (x : X) (hα : DifferentiableAt ℝ α x) (v : Array ℝ n) (z : X) :
    let S := forward R
    let ρ := fun y=>nativeRead R P (y,α y)
    let W := fun y=>liftField P (colArray v z) (y,α y)
    hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ W x))) ≤
      secondC (Precision.q B K) (Precision.a B K) n (Fintype.card (Cube (s*B)))*
          ‖fderiv ℝ ρ x‖^2*‖v‖^2*H (ρ x) z := by
  intro S ρ W
  let q₀ := Precision.q B K
  let a := Precision.a B K
  let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
  let μ := gibbs (scaledPotential U a)
  have hs₁ : smooth 1 P := smooth_mono (by norm_num) P hs
  obtain ⟨H₀,hH₀,hFirst⟩ := all_rows hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs₁ hP hR hw hb cap
  have hEq : H₀=H := discreteH_unique F μ hH₀ hH
  subst H₀
  let p := scaled R P
  let c := scalarRead R P v
  let Z₀ := (La p+Lb p) (S (colArray v z))
  let Z₁ := Lb p (S (W x))
  let D := fun y=>fderiv ℝ (primitive R P) (ρ y)
  let Bfield := fun w : Reads X n=>((flatten (d:=d)).comp (S.comp
    ((ContinuousLinearMap.apply ℝ A w).comp (fderiv ℝ D x))))
  have hBase := selected_probe_scaled_jet e R P hs hR hw hb cap α x hα (colArray v z)
  change hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ W x)))≤
    4*(2*(n:ℝ)+1)*hsSq e (Bfield (Z₀+Z₁)) at hBase
  have hρθ : DifferentiableAt ℝ (fun y : X=>(y,α y)) x := differentiableAt_id.prodMk hα
  have hρ : DifferentiableAt ℝ ρ x := by
    change DifferentiableAt ℝ (nativeRead R P ∘ (fun y : X=>(y,α y))) x
    exact ((nativeRead_reg R P hs₁).differentiable one_ne_zero (x,α x)).comp x hρθ
  have hD₀ : ContDiff ℝ 1 (fderiv ℝ (primitive R P)) :=
    (primitive_reg R P hs).fderiv_right (by norm_num)
  have hD : DifferentiableAt ℝ D x := (hD₀.differentiable one_ne_zero (ρ x)).comp x hρ
  have eB (w : Reads X n) : fderiv ℝ (fun y=>D y w) x =
      (ContinuousLinearMap.apply ℝ A w).comp (fderiv ℝ D x) :=
    ((ContinuousLinearMap.apply ℝ A w).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  have ePure : Z₀=colReads c z := pure_route_column R P v z
  let M := ‖fderiv ℝ ρ x‖^2
  let v₂ := ‖v‖^2
  let hZ := H (ρ x) z
  have hZ₀ : 0≤hZ := hPos _ _
  have ha : 0<a := Precision.a_pos (by omega)
  have hC := pow_le_pow_left₀ (norm_nonneg c) (scalarRead_bound R P hR hw v) 2
  rw [mul_pow] at hC
  have hPure : hsSq e (Bfield Z₀)≤54*(priceC q₀)^2*a*(2+2*(n:ℝ))^2*M*v₂*hZ := by
    have hB := hSecond e ρ x hρ z c
    change hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ (fun y=>D y (colReads c z)) x)))≤
      54*(priceC q₀)^2*a*M*‖c‖^2*hZ at hB
    rw [eB,←ePure] at hB
    exact hB.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by positivity)) hZ₀).trans_eq (by dsimp [v₂]; ring))
  have hW : ‖flatten (d:=d) (W x)‖^2≤firstC q₀ a n*v₂*hZ := by
    have h := hFirst x (α x) z v
    change ‖flatten (d:=d) (W x)‖^2≤
      24*(2*(n:ℝ)+1)*(priceC q₀)^2*a*(2+2*(n:ℝ))^2*v₂*hZ at h
    exact h
  have hLs : ‖(Lb p).comp S‖≤2+2*(n:ℝ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (ColdStartV13.VisitStackRoutedSmall.routes_norm p hw).1 (forward_norm_le R hR)
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hZZ : ‖Z₁‖^2≤(2+2*(n:ℝ))^2*firstC q₀ a n*v₂*hZ := by
    have hZ' : ‖Z₁‖≤(2+2*(n:ℝ))*‖flatten (d:=d) (W x)‖ :=
      (((Lb p).comp S).le_opNorm (W x)).trans
        (mul_le_mul hLs (flatten_norm_bounds (d:=d) (W x)).1 (norm_nonneg _) (by positivity))
    exact (((pow_le_pow_left₀ (norm_nonneg _) hZ' 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left hW (sq_nonneg _))).trans_eq (by ring)
  have hFeedback : hsSq e (Bfield Z₁)≤
      162*(priceC q₀*a)^2*(Fintype.card (Cube (s*B)):ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q₀ a n*M*v₂*hZ := by
    have h := hRough e ρ x hρ (W x)
    change hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ (fun y=>D y Z₁) x)))≤_ at h
    rw [eB] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hZZ (by positivity)).trans_eq (by ring))
  have eSum : Bfield (Z₀+Z₁)=Bfield Z₀+Bfield Z₁ := by
    ext w i
    change (flatten (d:=d) (S ((fderiv ℝ D x) w (Z₀+Z₁)))) i =
      (flatten (d:=d) (S ((fderiv ℝ D x) w Z₀))) i +
        (flatten (d:=d) (S ((fderiv ℝ D x) w Z₁))) i
    simp only [map_add,PiLp.add_apply]
  rw [eSum] at hBase
  have hSum := (hs_add_le e (Bfield Z₀) (Bfield Z₁)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hPure hFeedback) (by norm_num))
  exact (hBase.trans (mul_le_mul_of_nonneg_left hSum (by positivity))).trans_eq
    (by unfold secondC; dsimp [M,v₂,hZ]; ring)


/-- The original selected chart's frozen-observation HS estimate.
Both primitive bills come from the same actual scheduled program.
No extra analytic premise or vector norm substitutes for the physical
tested Frobenius energy. -/
theorem selected {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    (hn : n≤K) {U : X→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program X n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : mixedBlocks (V0808GainB2SelectedActual.ScheduledSlope.budget B K hK) R P)
    (hsmall : smallBlocks (V0808GainB2SelectedActual.ScheduledSlope.budget B K hK) (scaled R P))
    {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ X) (r : Slots m n) (hr : r.rows.Nodup)
    (e : Tape X n≃Tape X n) (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (rad : Fin m→ℝ) (hRad : ∀j,rad j≠0) (hMatch : ∀i,rad (label r i)=relativeRadius R i)
    (a' : Y) (b : Fin m→ℝ) (x z : X) :
    ∃ H : Reads X n→X→ℝ,
      DiscreteH (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
        (gibbs (scaledPotential U (Precision.a B K))) R H ∧
      (∀ w z,0≤H w z) ∧
    let C := VisitNativeTraceReinsertion.chart r hr e
    let α := fun u : X=>selectArray r (C.symm (u,a')).2
    let ρ := fun u : X=>nativeRead R P (u,α u)
    let W := fun u : X=>dArray C (C.symm (u,a')) (lift b z)-lift b z
    hsSq ε (fderiv ℝ (fun u=>scale rad hRad (W u)) x)≤
      secondC (Precision.q B K) (Precision.a B K) n (Fintype.card (Cube (s*B)))*
        (4*(2+2*(n:ℝ)))^2*(∑i,(b i)^2)*H (ρ x) z := by
  obtain ⟨H,hH,hPos,hSecond⟩ := V0808GainB2PureBill.PureGlobalSecond.actual
    hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
  have hRough : FeedbackBill (Precision.q B K) (Precision.a B K)
      (Fintype.card (Cube (s*B))) R P :=
    V0808GainB2FeedbackBill.RoughGlobalSecond.actual
      hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
  refine ⟨H,hH,hPos,?_⟩
  intro C α ρ W
  have hα : Differentiable ℝ α :=
    (selectArray r).differentiable.comp (differentiable_snd.comp
      (((parallelChart_jets r.pack r.fill (pack_fill r hr) e hE hI).2.differentiable
        (by norm_num)).comp (differentiable_id.prodMk (differentiable_const a'))))
  have hcap : (V0808GainB2SelectedActual.ScheduledSlope.budget B K hK : ℝ)*(2+2*(n:ℝ))≤1/4 :=
    (VisitStackScheduledRoutedBudget.actual_budget hB hK hdy hCut hn).1
  obtain ⟨Eₚ,hScaled,hInv,hD⟩ := V0808GainB2SelectedActual.ScheduledSlope.actual hB hK hdy hCut hn R P e he hI hw hsmall
  let c := secondC (Precision.q B K) (Precision.a B K) n (Fintype.card (Cube (s*B)))
  have ha : 0<Precision.a B K := Precision.a_pos (by omega)
  have hc : 0≤c := by dsimp only [c]; unfold secondC firstC; positivity
  exact V0808GainB2SelectedHSReceiver.receive ε R P hs r hr e he hE hI rad hRad hMatch Eₚ
    hScaled hInv a' b x z (hD (x,forward R (selectArray r a'))) hc H (hPos (ρ x) z)
    (native_hs hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP hR hw hb hcap
      H hH hPos hSecond hRough ε α x (hα x) (fromRows (fun i=>b (label r i))) z)

#print axioms native_hs
#print axioms selected
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedActual.native_hs
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedActual.selected
end
end ColdStartV13.V0808GainB2SelectedActual
