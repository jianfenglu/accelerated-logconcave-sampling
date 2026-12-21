import ColdStartV13.VisitStackWholeTreeTestedRows
import ColdStartV13.VisitStackHstarNumerics
import ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice

namespace ColdStartV13.VisitStackOriginalFrozenHSBill
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
open ColdStartV13.VisitGrid
open ColdStartV13.VisitStackAmbientCount (comparison_grid_count)
open ColdStartV13.VisitNativeChronologicalBridge (dArray scaled_read)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreeTestedRows (hs_rows)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitStackWholeNativeDerivative (firstC secondC)
open ColdStartV13.VisitStackHstarNumerics (commonPrice prices)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice (qInv_ge_sixteen k_le_qInv)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- The actual mixed HS native chart price, including its local
multiplicity and the normalized tested column, is still O_q(a).
The absolute cube count and the original exponent A are retained. -/
theorem row_price (D : Data d) {n : ℕ} (hn : n≤D.k) :
    4*((n:ℝ)+1)*(
      secondC D.q D.a n (Fintype.card (Cube D.p))*(8*(2+2*(n:ℝ)))^2)≤D.q⁻¹^99*D.a := by
  let b := D.q⁻¹
  let a := D.a
  let p := 2+2*(n:ℝ)
  let T := secondC D.q a n (Fintype.card (Cube D.p))
  have hA : 90≤D.A := by have := D.hA; omega
  have hq : 0<D.q := D.frame.q_pos
  have hq₂ : D.q≤1/2 := (scheduled_row_inputs hA D.k16 rfl D.cut).2.2.1
  have ha : 0≤a := D.pars.1.le
  have hb : (16:ℝ)≤b := qInv_ge_sixteen D
  have hb₁ : 1≤b := by linarith
  have hn' : (n:ℝ)≤b := ((by exact_mod_cast hn : (n:ℝ)≤D.k)).trans (k_le_qInv D)
  have hCard : (Fintype.card (Cube D.p):ℝ)≤8*b :=
    (comparison_grid_count hA D.k16 rfl).2
  have hNum : T*(p*(3/2))^2≤commonPrice D.q a := (prices hq hq₂ hA hn' hCard).2.1
  have hT : 0≤T := by dsimp only [T]; unfold secondC firstC; positivity
  have hRatio : (8*p)^2≤32*(p*(3/2))^2 := by nlinarith [sq_nonneg p]
  have hT' : T*(8*p)^2≤32*commonPrice D.q a := by
    calc
      _≤T*(32*(p*(3/2))^2) := mul_le_mul_of_nonneg_left hRatio hT
      _=32*(T*(p*(3/2))^2) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hNum (by norm_num)
  have hn₂ : (n:ℝ)+1≤2*b := by linarith
  have hPow : (2:ℝ)^90≤b^23 :=
    (by norm_num : (2:ℝ)^90≤16^23).trans (pow_le_pow_left₀ (by norm_num) hb 23)
  change 4*((n:ℝ)+1)*(T*(8*p)^2)≤b^99*a
  calc
    _≤(4*(2*b))*(32*commonPrice D.q a) := 
      mul_le_mul (mul_le_mul_of_nonneg_left hn₂ (by norm_num)) hT'
        (mul_nonneg hT (sq_nonneg _)) (by positivity)
    _=(2:ℝ)^90*a*b^24 := by unfold commonPrice; ring
    _≤b^23*a*b^24 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow ha) (by positivity)
    _=b^47*a := by ring
    _≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₁ (by decide : 47≤99)) ha

/-- Exact Frobenius decomposition of the full radius-paid frozen W
derivative, grouping the output by physical ambient rows. In particular
this is not a dimension multiple of a whole operator bound. -/
theorem physical_rows (C : S≃S) (hC : ContDiff ℝ 2 C) (hI : Differentiable ℝ C.symm)
    (r : Fin m→ℝ) (hr : ∀j,r j≠0) (v : Fin m→ℝ) (z x : X) (a' : A)
    {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) :
    let W := fun u : X=>dArray C (C.symm (u,a')) (lift v z)-lift v z
    hsSq basis (fderiv ℝ (fun u=>scale r hr (W u)) x)=
      ∑ k:Fin m,hsSq basis (fderiv ℝ (fun u=>r k • readBlock k (W u)) x) := by
  intro W
  let w : A := lift v z
  let D := fun y : S=>(fderiv ℝ C y ((0:X),w)).2
  have hD' : ContDiff ℝ 1 (fderiv ℝ C) := hC.fderiv_right (by norm_num)
  have hD : Differentiable ℝ D := by
    let F := ContinuousLinearMap.apply ℝ S ((0:X),w)
    change Differentiable ℝ ((Prod.snd : S→A) ∘ (⇑F ∘ fderiv ℝ C))
    exact differentiable_snd.comp (F.differentiable.comp (hD'.differentiable one_ne_zero))
  have hW : DifferentiableAt ℝ W x := by
    let input : X→S := fun u=>(u,a')
    have hIn : DifferentiableAt ℝ input x :=
      (show DifferentiableAt ℝ (id : X→X) x from differentiableAt_id).prodMk (differentiableAt_const a')
    have hY : DifferentiableAt ℝ (⇑C.symm ∘ input) x := (hI (x,a')).comp x hIn
    let G : X→A := D ∘ (⇑C.symm ∘ input)
    have hFun : W=(fun u : X=>G u-w) := rfl
    have hG : DifferentiableAt ℝ G x := (hD (C.symm (x,a'))).comp x hY
    rw [hFun]
    exact hG.sub (differentiableAt_const w)
  let V := fun u : X=>scale r hr (W u)
  have hV : DifferentiableAt ℝ V x := ((scale r hr).toContinuousLinearMap.differentiableAt).comp x hW
  change hsSq basis (fderiv ℝ V x)=_
  rw [hs_rows]
  apply Finset.sum_congr rfl
  intro k _
  have he : (fun u=>r k • readBlock k (W u))=(readBlock k) ∘ V :=
    funext (fun u=>(scaled_read r hr (W u) k).symm)
  rw [he]
  exact congrArg (hsSq basis) ((readBlock k).hasFDerivAt.comp x hV.hasFDerivAt).fderiv.symm

/-- Final dimension-free sparse Frobenius cost from the exact paid
physical row tests. The only count is the literal ambient slots
bounded by q⁻¹ (including identically zero unused coordinates). -/
theorem physical_sum (C : S≃S) (hC : ContDiff ℝ 2 C) (hI : Differentiable ℝ C.symm)
    (r : Fin m→ℝ) (hr : ∀j,r j≠0) (v : Fin m→ℝ) (z x : X) (a' : A)
    {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    {q a : ℝ} (hM : (m:ℝ)≤q⁻¹) (ha : 0≤a) (B : ℝ≥0∞) :
    let W := fun u : X=>dArray C (C.symm (u,a')) (lift v z)-lift v z
    (∀ k:Fin m,
      ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>r k • readBlock k (W u)) x))≤
        ENNReal.ofReal (q⁻¹^99*a)*B) →
    ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>scale r hr (W u)) x))≤
      ENNReal.ofReal (q⁻¹^100*a)*B := by
  intro W hRow
  let P := q⁻¹^99*a
  let g := fun k:Fin m=>hsSq basis (fderiv ℝ (fun u=>r k • readBlock k (W u)) x)
  have h₀ (k : Fin m) : 0≤g k := by
    unfold g hsSq
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hq : 0≤q⁻¹ := (Nat.cast_nonneg m).trans hM
  have hP : 0≤P := mul_nonneg (pow_nonneg hq _) ha
  have hg := physical_rows C hC hI r hr v z x a' basis
  change hsSq basis (fderiv ℝ (fun u=>scale r hr (W u)) x)=∑ k,g k at hg
  rw [hg,ENNReal.ofReal_sum_of_nonneg (fun k _=>h₀ k)]
  have hNum : (m:ℝ)*P≤q⁻¹^100*a := by
    calc
      _≤q⁻¹*P := mul_le_mul_of_nonneg_right hM hP
      _=_ := by dsimp only [P]; ring
  calc
    _≤∑_ : Fin m,ENNReal.ofReal P*B := Finset.sum_le_sum (fun k _=>hRow k)
    _=(m:ℝ≥0∞)*(ENNReal.ofReal P*B) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=ENNReal.ofReal ((m:ℝ)*P)*B := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m),ENNReal.ofReal_natCast,mul_assoc]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hNum) (by positivity)

end
end ColdStartV13.VisitStackOriginalFrozenHSBill
#print axioms ColdStartV13.VisitStackOriginalFrozenHSBill.row_price
#print axioms ColdStartV13.VisitStackOriginalFrozenHSBill.physical_rows

#print axioms ColdStartV13.VisitStackOriginalFrozenHSBill.physical_sum
