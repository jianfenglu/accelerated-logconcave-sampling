import ColdStartV13.V0808GainB2WholePreshearActual
import ColdStartV13.V0808GainFullCount
import ColdStartV13.VisitStackAuxiliaryTreeRestriction
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.VisitCoefficientWeightedTable
import ColdStartV13.VisitScheduledAccuracy

/-! Exact original full-table HS receiver. Native radius-matched one-row
bills are charged to the literal selected weighted retained table and
summed on the genuine pre-shear inverse. Untouched coordinates vanish.
The one-row map from discrete curvature to that same table is explicit. -/
namespace ColdStartV13.V0808GainB2WholeTable.Radius
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitStackAuxiliaryFullLabels
noncomputable section
variable {d p h : ℕ} {q L : ℝ}

def rowRadius (q : ℝ) : Ix p h→ℝ
  | none => 1
  | some (.inl w) => radius q w.val.2.1 (rayPath w.val)
  | some (.inr w) => radius q w.val.2.1 (rayPath w.val)

/-- Every complete-tree W/G tag receives its native radius; the
initial root, unused input directions and spare keep scale one. -/
def physicalRadius (q : ℝ) (k : Fin (M p h)) : ℝ :=
  if hk : ∃j : Ix p h,slot j=k then rowRadius q hk.choose else 1

theorem at_slot (q : ℝ) (j : Ix p h) : physicalRadius q (slot j)=rowRadius q j := by
  have hTag : ∃k : Ix p h,slot k=slot j := ⟨j,rfl⟩
  unfold physicalRadius
  rw [dite_eq_left hTag]
  have hPick : slot hTag.choose=slot j := hTag.choose_spec
  exact congrArg (rowRadius q) (slot_inj hPick)

theorem bounds (F : Frame p q L (V (Fin d))) (k : Fin (M p h)) :
    0<physicalRadius q k ∧ physicalRadius q k≤1 := by
  unfold physicalRadius
  split_ifs with hk
  · cases hk.choose with
    | none => exact ⟨zero_lt_one,le_rfl⟩
    | some b =>
      cases b with
      | inl w => exact radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
      | inr w => exact radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  · exact ⟨zero_lt_one,le_rfl⟩

end
end ColdStartV13.V0808GainB2WholeTable.Radius

open Set
open ColdStartV13.Precision ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.V0808GainB2SelectedActual (firstC secondC)
namespace ColdStartV13.V0808GainB2WholeTable.Numerics
noncomputable section

/-- There is sufficient smallness to pay the propagated whole-array
feedback *after* paying the real chronological cube cardinality. -/
theorem spare_small {q:ℝ} (hq:0<q) (hq₂:q≤1/2) {A:ℕ} (hA:90≤A):
    priceC q*q^A*(q⁻¹)^3≤(1/128:ℝ):=by
  have hq₁:q≤1:=hq₂.trans (by norm_num)
  have hpow:q^(A-12)≤(1/2:ℝ)^37:=
    (pow_le_pow_of_le_one hq.le hq₁ (by omega : 37≤A-12)).trans
      (pow_le_pow_left₀ hq.le hq₂ 37)
  have hExp:q^A=q^12*q^(A-12):=by rw [←pow_add,show 12+(A-12)=A from by omega]
  have hCancel:(q⁻¹)^12*q^12=1:=by rw [←mul_pow,inv_mul_cancel₀ hq.ne',one_pow]
  calc
    _ = 2^30*((q⁻¹)^12*q^12)*q^(A-12) := by rw [priceC,hExp]; ring
    _ = 2^30*q^(A-12) := by rw [hCancel,mul_one]
    _ ≤ 2^30*(1/2:ℝ)^37 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by norm_num

def commonPrice (q a:ℝ):ℝ:=2^82*a*(q⁻¹)^23

/-- Explicit O_q(a) squared prices for the same original chart,
including the native feedback and the sharp small perturbation needed
to preserve the weighted inverse-transposed root norm. -/
theorem prices {q:ℝ} (hq:0<q) (hq₂:q≤1/2) {A n card:ℕ} (hA:90≤A)
    (hn:(n:ℝ)≤q⁻¹) (hcard:(card:ℝ)≤8*q⁻¹):
    let a:=q^A
    let X:=q⁻¹
    firstC q a n≤commonPrice q a ∧
    secondC q a n card*((2+2*(n:ℝ))*(3/2))^2≤commonPrice q a ∧
    4*(12*priceC q)^2*a≤commonPrice q a ∧
    (21*X^2*a)*((12*priceC q)^2*a)≤1:=by
  intro a X
  let P:=priceC q
  have ha:0≤a:=by dsimp [a];positivity
  have hX:1≤X:=(one_le_inv₀ hq).2 (hq₂.trans (by norm_num))
  have hx:0≤X:=by linarith
  have hP:0≤P:=by unfold P priceC;positivity
  have hN:2*(n:ℝ)+1≤3*X:=by linarith
  have hN':2+2*(n:ℝ)≤4*X:=by linarith
  have hNs:(2+2*(n:ℝ))^2≤(4*X)^2:=pow_le_pow_left₀ (by positivity) hN' 2
  have hNs':((2+2*(n:ℝ))*(3/2))^2≤(6*X)^2:=pow_le_pow_left₀ (by positivity)
    (by nlinarith only [hN']) 2
  have hS:0≤firstC q a n:=by unfold firstC;positivity
  have hFirst:firstC q a n≤1152*P^2*a*X^3:=by
    unfold firstC
    calc
      _ ≤ 24*(3*X)*P^2*a*(4*X)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) (sq_nonneg P)) ha)
          hNs (by positivity) (by positivity)
      _ = _ := by ring
  have hs:0≤P*a*X^3:=by positivity
  have hsmall:P*a*X^3≤(1/128:ℝ):=spare_small hq hq₂ hA
  have hs₂:(P*a*X^3)^2≤(1/128:ℝ)^2:=pow_le_pow_left₀ hs hsmall 2
  have hX5:X^5≤X^6:=pow_le_pow_right₀ hX (by norm_num)
  have hX2:X^2≤X^6:=pow_le_pow_right₀ hX (by norm_num)
  have hFeed:a*(card:ℝ)*(n:ℝ)*firstC q a n≤1:=by
    calc
      _ ≤ a*(8*X)*X*(1152*P^2*a*X^3) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcard ha) hn
          (by positivity) (by positivity)) hFirst hS (by positivity)
      _ = 9216*(P*a)^2*X^5 := by ring
      _ ≤ 9216*(P*a)^2*X^6 := mul_le_mul_of_nonneg_left hX5 (by positivity)
      _ = 9216*(P*a*X^3)^2 := by ring
      _ ≤ 9216*(1/128:ℝ)^2 := mul_le_mul_of_nonneg_left hs₂ (by norm_num)
      _ ≤ 1 := by norm_num
  have hSec:secondC q a n card≤82944*P^2*a*X^3:=by
    have hB:
        162*(P*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n
          ≤162*P^2*a*(2+2*(n:ℝ))^2 := by
      calc
        _ = (162*P^2*a*(2+2*(n:ℝ))^2)*(a*(card:ℝ)*(n:ℝ)*firstC q a n) := by ring
        _ ≤ (162*P^2*a*(2+2*(n:ℝ))^2)*1 := mul_le_mul_of_nonneg_left hFeed (by positivity)
        _ = _ := mul_one _
    have hB':54*P^2*a*(2+2*(n:ℝ))^2+
        162*(P*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n≤216*P^2*a*(4*X)^2:=by
      calc
        _ ≤ 54*P^2*a*(2+2*(n:ℝ))^2+162*P^2*a*(2+2*(n:ℝ))^2 := add_le_add le_rfl hB
        _ = (216*P^2*a)*(2+2*(n:ℝ))^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hNs (by positivity)
    unfold secondC
    change 8*(2*(n:ℝ)+1)*(54*P^2*a*(2+2*(n:ℝ))^2+
      162*(P*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n)≤_
    calc
      _ ≤ 8*(3*X)*(216*P^2*a*(4*X)^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hN (by norm_num)) hB' (by positivity) (by positivity)
      _ = _ := by ring
  have hPval:P=2^30*X^9:=rfl
  have hCommon:commonPrice q a=2^82*a*X^23:=rfl
  have hXi:X^21≤X^23:=pow_le_pow_right₀ hX (by norm_num)
  have hXj:X^18≤X^23:=pow_le_pow_right₀ hX (by norm_num)
  refine ⟨hFirst.trans ?_,?_,?_,?_⟩
  · rw [hPval,hCommon]
    calc
      _ = (1152*2^60*a)*X^21 := by ring
      _ ≤ (1152*2^60*a)*X^23 := mul_le_mul_of_nonneg_left hXi (by positivity)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (1152:ℝ)*2^60≤2^82) ha) (by positivity)
  · calc
      _ ≤ (82944*P^2*a*X^3)*(6*X)^2 := mul_le_mul hSec hNs' (by positivity) (by positivity)
      _ = (2985984*2^60*a)*X^23 := by rw [hPval];ring
      _ ≤ commonPrice q a := by
        rw [hCommon]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2985984:ℝ)*2^60≤2^82) ha) (by positivity)
  · change 4*(12*P)^2*a≤_
    rw [hPval,hCommon]
    calc
      _ = (576*2^60*a)*X^18 := by ring
      _ ≤ (576*2^60*a)*X^23 := mul_le_mul_of_nonneg_left hXj (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (576:ℝ)*2^60≤2^82) ha) (by positivity)
  · change 21*X^2*a*((12*P)^2*a)≤1
    calc
      _ = 3024*(P*a)^2*X^2 := by ring
      _ ≤ 3024*(P*a)^2*X^6 := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = 3024*(P*a*X^3)^2 := by ring
      _ ≤ 3024*(1/128:ℝ)^2 := mul_le_mul_of_nonneg_left hs₂ (by norm_num)
      _ ≤ 1 := by norm_num
end
end ColdStartV13.V0808GainB2WholeTable.Numerics

namespace ColdStartV13.V0808GainB2WholeTable.Count
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.Precision
open Finset
noncomputable section

theorem comparison_grid_count {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) :
    (Fintype.card (Clock (s*A)):ℝ)≤8*(q A K)⁻¹ ∧
    (Fintype.card (Cube (s*A)):ℝ)≤8*(q A K)⁻¹ := by
  have hm : K≤M₀ A K := Nat.le_self_pow (by omega) _
  have hn : 1≤Precision.n A K := (show 1≤K by omega).trans
    (hm.trans (Nat.le_self_pow (by decide) _))
  have hQ : (Precision.n A K:ℝ)≤(q A K)⁻¹ := by
    rw [q,inv_inv]
    have hN : (1:ℝ)≤Precision.n A K := by exact_mod_cast hn
    simpa only [pow_one] using pow_le_pow_right₀ hN (show 1≤K by omega)
  have h := card_cube_le (s*A)
  have h₀ : (2^(s*A):ℕ)^4=Precision.n A K := by unfold Precision.n; rw [M₀_dyadic hdy]
  rw [h₀] at h
  have h' : (Fintype.card (Cube (s*A)):ℝ)≤8*(Precision.n A K:ℝ) := by exact_mod_cast h
  have hC := h'.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
  refine ⟨?_,hC⟩
  apply le_trans _ hC
  have hk : Fintype.card (Clock (s*A))≤Fintype.card (Cube (s*A)) := by
    simp only [Clock,Cube,Axis,Fintype.card_fin,Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact_mod_cast hk


end
end ColdStartV13.V0808GainB2WholeTable.Count

namespace ColdStartV13.V0808GainB2WholeTable
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
open ColdStartV13.VisitGrid
open ColdStartV13.V0808GainB2WholeTable.Count (comparison_grid_count)
open ColdStartV13.VisitNativeChronologicalBridge (dArray scaled_read)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreeTestedRows (hs_rows)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0808GainB2SelectedActual (firstC secondC)
open ColdStartV13.V0808GainB2WholeTable.Numerics (commonPrice prices)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitScheduledAccuracy (schedule_depth_le_inverse_q)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N Ix slot)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack fill outside)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.VisitNativeChronologicalBridge (dArray_slice)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)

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
  have hk : (D.k:ℝ)≤D.q⁻¹ := schedule_depth_le_inverse_q D.k16 (by omega)
  have hb : (16:ℝ)≤b := (show (16:ℝ)≤D.k by exact_mod_cast D.k16).trans hk
  have hb₁ : 1≤b := by linarith
  have hn' : (n:ℝ)≤b := ((by exact_mod_cast hn : (n:ℝ)≤D.k)).trans hk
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
private theorem untouched {m : ℕ} (C : State d m≃State d m)
    (hC : Differentiable ℝ C) (k : Fin m)
    (hOff : ∀y,readBlock k (C y).2=readBlock k y.2)
    (y : State d m) (b : Fin m→ℝ) (z : X) :
    readBlock k (dArray C y (lift b z)-lift b z)=0 := by
  let E := Equiv.refl (State d m)
  have hE : Differentiable ℝ E := differentiable_id
  have h := row_test C E hC hE k hOff y b z
  have hD : dArray E y=ContinuousLinearMap.id ℝ (ArraySpace m d) := by
    rw [dArray_slice E hE]
    exact fderiv_id
  rw [h,hD,ContinuousLinearMap.id_apply,sub_self,map_zero]

/-- The tested agent pays the literal retained table, including the
number of rows on its own ancestor chain, before ambient summation. -/
private theorem regroup {B c q a : ℝ} {n : ℕ}
    (hB : 0≤B) (hc : 0≤c) (hc₄ : c≤4) (h : 4*((n:ℝ)+1)*B≤q⁻¹^99*a)
    (G : ℝ≥0∞) :
    ENNReal.ofReal (B*c)*(((n+1:ℕ):ℝ≥0∞)*G)≤ENNReal.ofReal (q⁻¹^99*a)*G := by
  have hCast : (((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal ((n:ℝ)+1) := by
    calc
      _=ENNReal.ofReal (((n+1:ℕ):ℝ)) := (ENNReal.ofReal_natCast (n+1)).symm
      _=_ := congrArg ENNReal.ofReal (by simp only [Nat.cast_add,Nat.cast_one])
  have h' : B*c*((n:ℝ)+1)≤q⁻¹^99*a := by
    calc
      _≤(B*4)*((n:ℝ)+1) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc₄ hB) (by positivity)
      _=4*((n:ℝ)+1)*B := by ring
      _≤_ := h
  calc
    _=(ENNReal.ofReal (B*c)*(((n+1:ℕ):ℝ≥0∞)))*G := (mul_assoc _ _ _).symm
    _=ENNReal.ofReal (B*c*((n:ℝ)+1))*G := by rw [hCast,←ENNReal.ofReal_mul (mul_nonneg hB hc)]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h') (by positivity)

private theorem secondC_nonneg (q a : ℝ) (ha : 0≤a) (n card : ℕ) : 0≤secondC q a n card := by
  unfold secondC V0808GainB2SelectedActual.firstC
  positivity


/-- Aggregate the radius-weighted true active physical rows. The
contribution of every index not in the original chronological tree
is proved zero. The row input keeps the complete observed E₀ image
fixed and must already charge the same original retained table. -/
theorem actual {h : ℕ} (D : Data d) (height : D.H=h+1)
    (E₀ : B D.p h d≃B D.p h d)
    (hE : ContDiff ℝ 2 (native E₀)) (hI : Differentiable ℝ (native E₀).symm)
    (t : ℝ) (choice : D.ClockChoice) (x z : X)
    (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ) (hb : ∑j,(b j)^2≤4)
    {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) :
    let E := native E₀
    let sr : Fin (M D.p h)→ℝ := Radius.physicalRadius D.q
    let hs := fun k=>(Radius.bounds D.frame k).1.ne'
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let G := weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z))
    let W := fun u : X=>dArray E (E.symm (u,(E raw).2)) (lift b z)-lift b z
    (∀ j : Ix D.p h, ∃ n≤D.k,
      ENNReal.ofReal (hsSq basis (fderiv ℝ
        (fun u=>sr (slot j) • readBlock (slot j) (W u)) x))≤
        ENNReal.ofReal ((secondC D.q D.a n (Fintype.card (Cube D.p))*
          (8*(2+2*(n:ℝ)))^2)*(∑k,(b k)^2))*(((n+1:ℕ):ℝ≥0∞)*G)) →
    ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>scale sr hs (W u)) x))≤
      ENNReal.ofReal (D.q⁻¹^100*D.a)*G := by
  intro E sr hs y' raw G W hRows
  have hD : Differentiable ℝ E := hE.differentiable (by norm_num)
  have ha : 0≤D.a := D.pars.1.le
  have hB : 0≤∑j,(b j)^2 := Finset.sum_nonneg (fun j _=>sq_nonneg (b j))
  have hM : (M D.p h:ℝ)≤D.q⁻¹ := by
    rw [show h=D.H-1 by omega]
    exact V0808GainFullCount.actual D
  refine physical_sum E hE hI sr hs b z x (E raw).2 basis hM ha G ?_
  intro k
  by_cases hk : ∃ j : Ix D.p h,slot j=k
  · obtain ⟨j,rfl⟩ := hk
    obtain ⟨n,hn,hRow⟩ := hRows j
    exact hRow.trans (regroup
      (mul_nonneg (secondC_nonneg D.q D.a ha n _) (sq_nonneg _))
      hB hb (row_price D hn) G)
  · have hOff (s : State d (M D.p h)) : readBlock k (E s).2=readBlock k s.2 := by
      change peek k (s+fill D.p h d (E₀ (pack D.p h d s)-pack D.p h d s))=peek k s
      rw [map_add,outside k (fun j hj=>hk ⟨j,hj⟩),add_zero]
    have h0 : (fun u : X=>sr k • readBlock k (W u))=(fun _=>0) := by
      funext u
      change sr k • readBlock k (dArray E (E.symm (u,(E raw).2)) (lift b z)-lift b z)=0
      rw [untouched E hD k hOff _ b z,smul_zero]
    rw [h0]
    simp [hsSq]

/-- Charge the exact preshear output of the strict native one-row
theorem to its own scaled discrete curvature. The sole supplied
cost is for the literal read at C.symm(x,a'), never a different chart. -/
theorem row_charge {C₀ H : ℝ} (hC : 0≤C₀) (G : ℝ≥0∞)
    (t : ℝ) (n : ℕ) (hRow : t≤C₀*H)
    (hCharge : ENNReal.ofReal H≤(((n+1:ℕ):ℝ≥0∞)*G)) :
    ENNReal.ofReal t≤ENNReal.ofReal C₀*(((n+1:ℕ):ℝ≥0∞)*G) := by
  calc
    _≤ENNReal.ofReal (C₀*H) := ENNReal.ofReal_le_ofReal hRow
    _=ENNReal.ofReal C₀*ENNReal.ofReal H := ENNReal.ofReal_mul hC
    _≤_ := mul_le_mul_of_nonneg_left hCharge zero_le


end
end ColdStartV13.V0808GainB2WholeTable
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.Radius.at_slot
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.Radius.bounds
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.row_price
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.physical_rows
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.physical_sum
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.actual
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.row_charge
namespace ColdStartV13.V0808GainB2WholeTable
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitNativeChronologicalBridge (dArray selectArray label relativeRadius)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitStackScaledPath (Program chart weightsOk smallBlocks)
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808GainB2SelectedActual (firstC secondC)
open ColdStartV13.V0808GainB2SelectedActual.ScheduledSlope (budget)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.GibbsCurvature
open scoped ContDiff NNReal ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 890000
variable {d h n : ℕ}
local notation "X" => Space d

/-- One actual full-inverse physical row, consumed by the aggregate.
The charge premise is exactly the native discrete curvature at the
same raw full-tree state under the original weighted retained table.
There is no equality between the selected inverse and the full one. -/
theorem charged_row (D : Data d) (height : D.H=h+1) (hn : n≤D.k)
    (R : Radii n) (P : Program X n) (hS : smooth 2 P) (hReal : Realized D.frame D.p1 R P)
    (hR : unitRadii R) (hW : weightsOk (scaled R P))
    (hmix : mixedBlocks (budget D.A D.k D.k16) R P)
    (hsmall : smallBlocks (budget D.A D.k D.k16) (scaled R P))
    (r : Slots (M D.p h) n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (he : ∀v,e v=chart P v) (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (C : State d (M D.p h)≃State d (M D.p h))
    (hPos : ∀y,(C y).1=y.1) (hC : Differentiable ℝ C) (hCi : Differentiable ℝ C.symm)
    (j : Idx n) (hRow : ∀y,readBlock (label r j) (C y).2=
      readBlock (label r j) (VisitNativeTraceReinsertion.chart r hr e y).2)
    (hScale : ∀j,Radius.physicalRadius D.q (label r j)=relativeRadius R j)
    (t : ℝ) (choice : D.ClockChoice) (x z : X)
    (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ)
    {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) :
    let sr : Fin (M D.p h)→ℝ := Radius.physicalRadius D.q
    let hs := fun k=>(Radius.bounds D.frame k).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) sr hs)
    let y' : ArraySpace (Total D.p (h+1)+1) d :=
      (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let Htable := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
    let W := fun u : X=>dArray C (C.symm (u,(C raw).2)) (lift b z)-lift b z
    LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm →
    (∀ H : Reads X n→X→ℝ, DiscreteH D.frame (gibbs (scaledPotential D.U D.a)) R H →
      ENNReal.ofReal (H (nativeRead R P (x,selectArray r raw.2)) z)≤(((n+1:ℕ):ℝ≥0∞)*Htable)) →
    ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>sr (label r j) • readBlock (label r j) (W u)) x))≤
      ENNReal.ofReal ((secondC D.q D.a n (Fintype.card (Cube D.p))*
        (8*(2+2*(n:ℝ)))^2)*(∑k,(b k)^2))*(((n+1:ℕ):ℝ≥0∞)*Htable) := by
  intro sr hs L y' raw Htable W hInv hCharge
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨H,hH,_,hFrozen⟩ := V0808GainB2WholePreshearActual.actual (B:=D.A) (K:=D.k) (s:=D.s)
    hA D.k16 rfl D.cut hn D.hk D.hsc D.hU D.hlip D.x₀ D.hmode R P hS hReal hR hW hmix hsmall
    r hr e he heD heI C hPos hC hCi j hRow sr hs hScale hInv
  have hX : C.symm (x,(C raw).2)=raw := by
    have hPair : (x,(C raw).2)=C raw := Prod.ext (hPos raw).symm rfl
    rw [hPair,C.symm_apply_apply]
  let Pq := (secondC D.q D.a n (Fintype.card (Cube D.p))*(8*(2+2*(n:ℝ)))^2)*(∑k,(b k)^2)
  have hTest := hFrozen basis (C raw).2 b x z
  change hsSq basis (fderiv ℝ (fun u=>sr (label r j) • readBlock (label r j) (W u)) x)≤
    Pq*H (nativeRead R P (x,selectArray r (C.symm (x,(C raw).2)).2)) z at hTest
  rw [hX] at hTest
  have hPq : 0≤Pq := by
    dsimp only [Pq]
    unfold secondC firstC
    have := D.pars.1
    positivity
  exact row_charge hPq Htable _ n hTest (hCharge H hH)

end
end ColdStartV13.V0808GainB2WholeTable
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTable.charged_row
