import ColdStartV13.V0808GainB2SelectedActual
import ColdStartV13.VisitStackWholeTreeTestedRows

/-! B2's radius-scaled selected read along the actual *complete* frozen
observed tree. The ancestor path need not commute with the full inverse;
only the restriction of the genuine scaled raw trajectory is used. -/
namespace ColdStartV13.V0808GainB2WholePreshearActual.WholeChartSlope
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackProgramRegularity (observedArray)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitPhysicalDiagonalMark ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (generic_position_route_norm budget)
open ColdStartV13.V0808GainB2SelectedScheduledRead (scale_selected observed_scale)
open ColdStartV13.VisitStackScheduledRoutedBudget (actual_budget)
open ColdStartV13.VisitStackDisplacement (displacement)
open scoped NNReal
noncomputable section
set_option maxHeartbeats 720000
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "Y" => ArraySpace m d
local notation "S" => State d m

theorem selected_read (r : Slots m n) (a : Y) (i : Idx n) :
    VisitStackArrayRows.read i (selectArray r a)=readBlock (label r i) a := by
  change VisitStackArrayRows.read i ((splitCLM n (r.pack (0,a))).2)=_
  rw [split_second,read_pack]
  rfl

/-- Derivative of a selected raw path has operator norm at most one
as a map from the genuine full weighted curve; no r⁻¹ factor. -/
theorem select_norm (r : Slots m n) : ‖selectPair (d:=d) r‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul,select_pair,Prod.norm_def,Prod.norm_def]
  change max ‖y.1‖ ‖selectArray r y.2‖≤max ‖y.1‖ ‖y.2‖
  refine max_le (le_max_left ‖y.1‖ ‖y.2‖) (le_trans ?_ (le_max_right ‖y.1‖ ‖y.2‖))
  apply max_le_all_rows
  intro i
  rw [selected_read]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [full_energy]
  exact Finset.single_le_sum (f:=fun k : Fin m=>‖readBlock k y.2‖^2)
    (fun k _=>sq_nonneg ‖readBlock k y.2‖) (Finset.mem_univ (label r i))


/-- The actual local chronological read along a frozen *full* physical
output. The ancestor routes are evaluated on the honest raw preimage,
not by falsely identifying the ancestor subchart with the other final
tree output ports. Only the single global radius-conjugated inverse
enters the price. -/
theorem actual (r : Slots m n) (R : Radii n) (P : Program X n)
    (ω : Fin m→ℝ) (hω : ∀j,ω j≠0)
    (hMatch : ∀j,ω (label r j)=relativeRadius R j)
    (C : S≃S) (hPos : ∀y,(C y).1=y.1)
    (hW : weightsOk (scaled R P))
    (hChart : LipschitzWith 2 (chart (scaled R P)))
    (hInv : let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) ω hω)
      LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm)
    (a' : Y) :
    let α := fun x : X=>selectArray r (C.symm (x,a')).2
    let ρ := fun x : X=>nativeRead R P (x,α x)
    LipschitzWith (8*(2+2*(n:NNReal))) ρ := by
  intro α ρ
  let D := scale (d:=d) ω hω
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr D
  let χ := (L.symm.toEquiv.trans C).trans L.toEquiv
  let f := fun x : X => (x,D a')
  let K := fun x : X=>selectPair r (χ.symm (f x))
  have hF : LipschitzWith 1 f := by
    simpa only [f,id_eq,max_eq_left (show (0:NNReal)≤1 from zero_le)] using
      (LipschitzWith.id : LipschitzWith 1 (id : X→X)).prodMk (LipschitzWith.const (D a'))
  have hSn : ‖selectPair (d:=d) r‖₊≤(1:NNReal) :=
    NNReal.coe_le_coe.mp (by exact_mod_cast (select_norm (d:=d) r))
  have hS : LipschitzWith 1 (selectPair (d:=d) r) :=
    (selectPair (d:=d) r).lipschitzWith.weaken hSn
  have hK : LipschitzWith 2 K := by
    have hI : LipschitzWith 2 χ.symm := hInv
    simpa only [K,Function.comp_def,mul_one,one_mul] using hS.comp (hI.comp hF)
  have hKval (x : X) : K x=(x,forward R (α x)) := by
    have hf' : L.symm (f x)=(x,a') := by
      change (x,D.symm (D a'))=(x,a')
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have hp : (C.symm (x,a')).1=x := (hPos (C.symm (x,a'))).symm.trans
      (congrArg Prod.fst (C.apply_symm_apply (x,a')))
    change selectPair r (L (C.symm (L.symm (f x))))=_
    rw [hf']
    change selectPair r ((C.symm (x,a')).1,D (C.symm (x,a')).2)=_
    rw [select_pair,scale_selected r R ω hω hMatch,hp]
  let P₀ := scaled R P
  let O := fun y : X×A=>observedArray P₀ y
  let V := fun y : Tape X n=>(splitCLM n y).2
  have hM : LipschitzWith 1 (packCLM (E:=X) n) :=
    (packCLM (E:=X) n).lipschitzWith.weaken (NNReal.coe_le_coe.mp (packCLM_norm_le (E:=X) n))
  have hSplit : LipschitzWith 1 (splitCLM (E:=X) n) :=
    (splitCLM (E:=X) n).lipschitzWith.weaken (NNReal.coe_le_coe.mp (splitCLM_norm_le (E:=X) n))
  have hV : LipschitzWith 1 V := by
    simpa only [V,Function.comp_def,one_mul] using
      (LipschitzWith.prod_snd (α:=X) (β:=A)).comp hSplit
  have hOEq : O=V ∘ chart P₀ ∘ ⇑(packCLM (E:=X) n) := by
    funext y
    change unpack (chart P₀ (pack y.1 y.2))=(splitCLM n (chart P₀ (packCLM n y))).2
    rw [packCLM_apply,split_second]
  have hO : LipschitzWith 2 O := by
    rw [hOEq]
    have ht : LipschitzWith 2 (chart P₀) := hChart
    simpa only [mul_one,one_mul,Function.comp_assoc] using hV.comp (ht.comp hM)
  let c : NNReal := 2+2*(n:NNReal)
  have ⟨hx,ha⟩ := generic_position_route_norm P₀ hW
  have hb := (routes_norm P₀ hW).1
  have hxL : LipschitzWith c (Lx P₀) := (Lx P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hx)
  have haL : LipschitzWith c (La P₀) := (La P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp ha)
  have hbL : LipschitzWith c (Lb P₀) := (Lb P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hb)
  have hρ : ρ=(fun x : X=>Lx P₀ x+La P₀ (K x).2+Lb P₀ (O (K x))) := by
    funext x
    have hObs : O (K x)=forward R (observedArray P (x,α x)) := by
      change observedArray P₀ (K x)=_
      rw [hKval]
      exact observed_scale R P x (α x)
    calc
      _=readInputs P₀ x (forward R (α x)) (forward R (observedArray P (x,α x))) :=
        (routed_exact P₀ x (forward R (α x)) (forward R (observedArray P (x,α x)))).symm
      _=Lx P₀ x+La P₀ (forward R (α x))+Lb P₀ (forward R (observedArray P (x,α x))) :=
        routed_exact P₀ _ _ _
      _=_ := by rw [hObs,hKval]
  rw [hρ]
  have hL := (hxL.add (haL.comp ((LipschitzWith.prod_snd (α:=X) (β:=A)).comp hK))).add
    (hbL.comp (hO.comp hK))
  have hBudget : c+c*(1*2)+c*(2*2)≤8*(2+2*(n:NNReal)) := by
    change c+c*(1*2)+c*(2*2)≤8*c
    calc
      _=7*c := by ring
      _≤_ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  simpa only [Function.comp_def] using hL.weaken hBudget


/-- Derive the local chronological chart’s Lipschitz bound at exactly
the physical scheduled block cap, and evaluate the slope on the actual
whole unmodified inverse that appears in the manuscript. -/
theorem scheduled {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    (hn : n≤K) (r : Slots m n) (R : Radii n) (P : Program X n)
    (rad : Fin m→ℝ) (hr : ∀j,rad j≠0) (hMatch : ∀i,rad (label r i)=relativeRadius R i)
    (C : S≃S) (hPos : ∀y,(C y).1=y.1) (hw : weightsOk (scaled R P))
    (hb : smallBlocks (budget B K hK) (scaled R P))
    (hInv : let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) rad hr)
      LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm)
    (a' : Y) (x : X) :
    let α := fun u : X=>selectArray r (C.symm (u,a')).2
    ‖fderiv ℝ (fun u : X=>nativeRead R P (u,α u)) x‖≤8*(2+2*(n:ℝ)) := by
  intro α
  let Q := scaled R P
  let b := budget B K hK
  have hBgt : (b:ℝ)*(2*(2+2*(K:ℝ)))≤1/4 := (actual_budget hB hK hdy hCut hn).2.1
  have hPrice : b*(2*(2+2*(K:NNReal)))≤1/4 := by exact_mod_cast hBgt
  have hb4 : b≤(1/4:NNReal) := by
    have hl : (1:ℝ)≤2*(2+2*(K:ℝ)) := by linarith [show 0≤(K:ℝ) by positivity]
    exact NNReal.coe_le_coe.mp ((le_mul_of_one_le_right b.coe_nonneg hl).trans hBgt)
  have hT : (1/4:NNReal)≤1 :=
    NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤((1:NNReal):ℝ))
  have hΔ := uniform_prefix Q hn hw hb hT hb4 hPrice
  have hv : (fun z=>z+displacement (chart Q) z)=chart Q := by
    funext z
    unfold displacement
    abel
  have hW := LipschitzWith.id.add hΔ
  change LipschitzWith (1+1/4) (fun z : Tape X n=>z+displacement (chart Q) z) at hW
  rw [hv] at hW
  have hCap : (1+1/4:NNReal)≤2 :=
    NNReal.coe_le_coe.mp (by norm_num : (((1+1/4:NNReal):ℝ)≤((2:NNReal):ℝ)))
  have hChart : LipschitzWith 2 (chart Q) := hW.weaken hCap
  have hL := actual r R P rad hr hMatch C hPos hw hChart hInv a'
  have hh := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=x) hL
  simpa only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast] using hh

#print axioms actual
#print axioms scheduled
#assert_standard_axioms ColdStartV13.V0808GainB2WholePreshearActual.WholeChartSlope.actual
#assert_standard_axioms ColdStartV13.V0808GainB2WholePreshearActual.WholeChartSlope.scheduled
end
end ColdStartV13.V0808GainB2WholePreshearActual.WholeChartSlope

namespace ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (inverse_lip_of_displacement)
open scoped NNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- Euclidean output accumulation charges each physical block once.
The linear count is a conservative bound, independent of spatial d. -/
theorem array_lip (f : S→A) {B : NNReal}
    (h : ∀ k,LipschitzWith B (fun y=>readBlock k (f y))) :
    LipschitzWith (((m:NNReal)+1)*B) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  let p := (B:ℝ)*dist x y
  have hp : 0≤p := mul_nonneg B.coe_nonneg dist_nonneg
  have hR (k : Fin m) : ‖readBlock k (f x-f y)‖≤p := by
    rw [map_sub,←dist_eq_norm]
    exact (h k).dist_le_mul x y
  have hn : ‖f x-f y‖^2≤(m:ℝ)*p^2 := by
    rw [full_energy]
    calc
      _ ≤ ∑ _ : Fin m,p^2 := Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hR i) 2)
      _ = _ := by simp
  have hm : (m:ℝ)≤((m:ℝ)+1)^2 := by nlinarith [sq_nonneg (m:ℝ)]
  have hM : ‖f x-f y‖^2≤(((m:ℝ)+1)*p)^2 :=
    hn.trans ((mul_le_mul_of_nonneg_right hm (sq_nonneg p)).trans_eq (mul_pow _ _ _).symm)
  have hB : ‖f x-f y‖≤((m:ℝ)+1)*p :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hM
  simpa only [p,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,mul_assoc] using hB

theorem diagonal_norm (r : Fin m→ℝ) (hr : ∀j,r j≠0) (hR : ∀j,|r j|≤1) :
    ‖(scale (d:=d) r hr).toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [full_energy,full_energy]
  apply Finset.sum_le_sum
  intro j _
  change ‖readBlock j (scale r hr a)‖^2≤‖readBlock j a‖^2
  rw [scaled_read,norm_smul,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hR j)) 2

/-- The actual full-tree inverse is bounded after the literal radius
conjugation. No claim about the operator norm of L⁻¹ is used. -/
theorem actual (C : S≃S) (hC : ∀ y,(C y).1=y.1)
    (r : Fin m→ℝ) (hr : ∀j,r j≠0) (hR : ∀j,|r j|≤1)
    {B : NNReal} (hB : ((((m:NNReal)+1)*B):ℝ)≤1/2)
    (hRow : ∀ k,LipschitzWith B (fun v : S=>
      let u := (v.1,(scale r hr).symm v.2);readBlock k ((C u).2-u.2))) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    let C₀ := (L.symm.toEquiv.trans C).trans L.toEquiv
    LipschitzWith 2 C₀.symm := by
  intro L C₀
  let f : S→A := fun v=>(C (L.symm v)).2-(L.symm v).2
  have hf : LipschitzWith (((m:NNReal)+1)*B) f := array_lip f hRow
  let Q : A→L[ℝ]S :=
    (0:A→L[ℝ]X).prod (scale r hr).toContinuousLinearMap
  have hQ : ‖Q‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    change ‖((0:X),scale r hr a)‖≤‖a‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact ((scale r hr).toContinuousLinearMap.le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (diagonal_norm r hr hR))
  have hEq : (fun y : S=>C₀ y-y)=Q ∘ f := by
    funext y
    apply Prod.ext
    · change (C (L.symm y)).1-y.1=0
      rw [hC]
      exact sub_self _
    · change scale r hr (C (L.symm y)).2-y.2=scale r hr ((C (L.symm y)).2-(L.symm y).2)
      rw [map_sub]
      have he : scale r hr ((L.symm y).2)=y.2 := (scale r hr).apply_symm_apply _
      rw [he]
  have hd : LipschitzWith (((m:NNReal)+1)*B) (fun y : S=>C₀ y-y) := by
    rw [hEq]
    have hQL : LipschitzWith 1 Q := Q.lipschitzWith.weaken (NNReal.coe_le_coe.mp hQ)
    simpa only [one_mul] using hQL.comp hf
  exact inverse_lip_of_displacement (T:=((m:NNReal)+1)*B) C₀ (by exact_mod_cast hB) hd

end
end ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse
#print axioms ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse.array_lip
#print axioms ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse.diagonal_norm
#print axioms ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse.actual

namespace ColdStartV13.V0808GainB2WholePreshearActual
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.VisitGrid
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath (Program weightsOk smallBlocks)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackFlatRows (flatten)
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead liftField liftField_reg smooth_mono)
open ColdStartV13.V0808GainB2SelectedActual (secondC firstC native_hs)
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (budget)
open ColdStartV13.V0808GainB2SelectedScheduledRead (native chart_eq_full native_readout)
open ColdStartV13.V0808GainB2SelectedHSReceiver (scale_fill column_square)
open ColdStartV13.VisitStackScheduledRoutedBudget (actual_budget)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "Y" => ArraySpace m d
local notation "T" => Tape X n
local notation "S" => State d m

/-- One literal original `L · ∂W` row, differentiated holding the
full observed tree array and the spatial test vector fixed. Its
curvature belongs to the same exact physical Book as the first W
row, without any independent local-inverse or raw frozen test. -/
theorem actual {B K s : ℕ} {κ : ℝ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K) (hn : n≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (R : Radii n) (P : Program X n) (hS : smooth 2 P)
    (hReal : Realized (posteriorFrame hB hK hdy hCut hk hSC hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hR : unitRadii R) (hW : weightsOk (scaled R P))
    (hmix : mixedBlocks (budget B K hK) R P)
    (hsmall : smallBlocks (budget B K hK) (scaled R P))
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (C : S≃S) (hPos : ∀y,(C y).1=y.1) (hC : Differentiable ℝ C)
    (hCi : Differentiable ℝ C.symm)
    (i : Idx n) (hRow : ∀y,readBlock (label r i) (C y).2=readBlock (label r i) (VisitNativeTraceReinsertion.chart r hr e y).2)
    (wgt : Fin m→ℝ) (hwgt : ∀j,wgt j≠0) (hScale : ∀j,wgt (label r j)=relativeRadius R j)
    (hInv : let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) wgt hwgt)
      LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hSC hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads X n→X→ℝ, DiscreteH F μ R H ∧ (∀Z z,0≤H Z z) ∧
      ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) (a' : Y)
        (b : Fin m→ℝ) (x z : X),
        let ρ := fun u : X=>nativeRead R P (u,selectArray r (C.symm (u,a')).2)
        let W := fun u : X=>readBlock (label r i) (dArray C (C.symm (u,a')) (lift b z)-lift b z)
        hsSq basis (fderiv ℝ (fun u=>wgt (label r i) • W u) x)≤
          secondC q a n (Fintype.card (Cube (s*B)))*(8*(2+2*(n:ℝ)))^2*
            (∑j,(b j)^2)*H (ρ x) z := by
  intro q a F μ
  obtain ⟨H,hH,hNonneg,hPure⟩ := V0808GainB2PureBill.PureGlobalSecond.actual
    hB hK hdy hCut hk hU hSC hLip x₀ hmode R P hS hReal
  have hFeedback : V0808GainB2SelectedActual.FeedbackBill q a (Fintype.card (Cube (s*B))) R P :=
    V0808GainB2FeedbackBill.RoughGlobalSecond.actual
      hB hK hdy hCut hk hU hSC hLip x₀ hmode R P hS hReal
  have hcap : (budget B K hK:ℝ)*(2+2*(n:ℝ))≤1/4 :=
    (actual_budget hB hK hdy hCut hn).1
  let c := native e
  have hF : VisitNativeTraceReinsertion.chart r hr e=fullFor r hr c :=
    chart_eq_full r hr e
  have hE (y : X×A) : c y=(y.1,observedArray P y) :=
    native_readout P e he y.1 y.2
  have hx (y : X×A) : (c y).1=y.1 := by rw [hE y]
  have hc : Differentiable ℝ c := by
    let τ := tapeIso (E:=X) n
    change Differentiable ℝ (⇑τ.symm ∘ (⇑e ∘ ⇑τ))
    exact τ.symm.differentiable.comp ((heD.differentiable (by norm_num)).comp τ.differentiable)
  have hCh : Differentiable ℝ (VisitNativeTraceReinsertion.chart r hr e) :=
    ((parallelChart_jets r.pack r.fill (pack_fill r hr) e heD heI).1).differentiable (by norm_num)
  have hFull : Differentiable ℝ (fullFor r hr c) := hF ▸ hCh
  refine ⟨H,hH,hNonneg,?_⟩
  intro I hI basis a' b x z ρ W
  let α := fun u : X=>selectArray r (C.symm (u,a')).2
  let v := fromRows (fun j=>b (label r j))
  let G := fun u : X=>liftField P (colArray v z) (u,α u)
  let F₀ : A→L[ℝ]Y := (fillArray (d:=d) r).comp (forward R)
  let O : A→L[ℝ]X := (readBlock (label r i)).comp F₀
  have hα : Differentiable ℝ α :=
    (selectArray r).differentiable.comp (differentiable_snd.comp
      (hCi.comp (differentiable_id.prodMk (differentiable_const a'))))
  have hG : DifferentiableAt ℝ G x := by
    let input : X→X×A := fun u=>(u,α u)
    have hArg : DifferentiableAt ℝ input x := by
      have hId : DifferentiableAt ℝ (id : X→X) x := differentiableAt_id
      exact hId.prodMk (hα x)
    have hLift : DifferentiableAt ℝ (liftField P (colArray v z)) (input x) :=
      (liftField_reg P hS (colArray v z)).differentiable one_ne_zero (input x)
    have eG : (liftField P (colArray v z)) ∘ input=G := rfl
    rw [←eG]
    exact hLift.comp x hArg
  have hFun : (fun u=>wgt (label r i) • W u)=O ∘ G := by
    funext u
    let y := C.symm (u,a')
    have hy : y.1=u := (hPos y).symm.trans (congrArg Prod.fst (C.apply_symm_apply (u,a')))
    have hA := full_array_displacement r hr c hx hc hFull y.1 y.2 z b
    have hObs : (fun t=>(c (y.1,t)).2)=fun t=>observedArray P (y.1,t) := by
      funext t
      rw [hE (y.1,t)]
    rw [hObs] at hA
    have hDisp : dArray (VisitNativeTraceReinsertion.chart r hr e) y (lift b z)-lift b z=fillArray r (G u) := by
      rw [hF]
      change dArray (fullFor r hr c) y (lift b z)-lift b z=
        fillArray r (liftField P (colArray v z) (u,selectArray r y.2))
      rw [←hy]
      exact hA
    have hh := congrArg (fun V : Y=>readBlock (label r i) V)
      (scale_fill r hr R wgt hwgt hScale (G u))
    change readBlock (label r i) (scale wgt hwgt (fillArray r (G u)))=O (G u) at hh
    rw [scaled_read] at hh
    change wgt (label r i) • readBlock (label r i) (dArray C y (lift b z)-lift b z)=_
    rw [row_test C (VisitNativeTraceReinsertion.chart r hr e) hC hCh (label r i) hRow y b z,hDisp]
    exact hh
  rw [hFun, (O.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  have hRestrict : hsSq basis (O.comp (fderiv ℝ G x))≤
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ G x))) := by
    unfold hsSq
    apply Finset.sum_le_sum
    intro j _
    let a := forward R (fderiv ℝ G x (basis j))
    change ‖readBlock (label r i) (fillArray r a)‖^2≤‖flatten a‖^2
    rw [←fill_energy r hr,full_energy]
    exact Finset.single_le_sum (fun k _=>sq_nonneg ‖readBlock k (fillArray r a)‖) (Finset.mem_univ _)
  have hdρ : ‖fderiv ℝ ρ x‖≤8*(2+2*(n:ℝ)) :=
    WholeChartSlope.scheduled hB hK hdy hCut hn r R P wgt hwgt hScale C hPos hW hsmall hInv a' x
  have hV : ‖v‖^2≤∑j,(b j)^2 := column_square r b
  have ha' : 0<Precision.a B K := Precision.a_pos (by omega : 1≤K)
  have ha : 0≤a := ha'.le
  let Q₀ := secondC q a n (Fintype.card (Cube (s*B)))
  have hQ : 0≤Q₀ := by dsimp only [Q₀]; unfold secondC firstC; positivity
  have hNative := native_hs hB hK hdy hCut hk hU hSC hLip x₀ hmode R P hS hReal
    hR hW hmix hcap H hH hNonneg hPure hFeedback basis α x (hα x) v z
  change hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ G x))) ≤
    Q₀*‖fderiv ℝ ρ x‖^2*‖v‖^2*H (ρ x) z at hNative
  exact hRestrict.trans (hNative.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdρ 2) hQ) hV
        (sq_nonneg _) (mul_nonneg hQ (sq_nonneg _)))
      (hNonneg (ρ x) z)))

end
end ColdStartV13.V0808GainB2WholePreshearActual
#print axioms ColdStartV13.V0808GainB2WholePreshearActual.actual

#assert_standard_axioms ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse.actual
#assert_standard_axioms ColdStartV13.V0808GainB2WholePreshearActual.actual
