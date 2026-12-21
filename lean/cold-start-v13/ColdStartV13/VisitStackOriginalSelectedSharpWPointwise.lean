import ColdStartV13.VisitStackWholeTreeFirstTestedRow
import ColdStartV13.VisitStackWholeTreeTestedRows
import ColdStartV13.VisitStackWholeTreeWBookCarrier
import ColdStartV13.VisitStackWholeTreePhysicalWRootTable
import ColdStartV13.VisitStackWholeTreePhysicalWTableRow
import ColdStartV13.VisitTerminalRoughLagCard
import ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice

namespace ColdStartV13.VisitStackOriginalWPolynomial
open ColdStartV13.VisitStackWholeTreeFirstTestedRow (firstC)
open ColdStartV13.VisitScheduledInverseScore (priceC)
noncomputable section

/-- One whole physical row sum, its true chronological Hessian
multiplicity, and a column of norm at most two cost only q⁻¹⁰⁰ a.
The a factor is preserved; no comparison a≤ξ is used. -/
theorem actual {q a : ℝ} {m n : ℕ} (hb : 2≤q⁻¹) (ha : 0≤a)
    (hm : (m:ℝ)≤q⁻¹) (hn : (n:ℝ)≤q⁻¹) :
    4*(m:ℝ)*((n:ℝ)+1)*firstC q a n≤q⁻¹^100*a := by
  let b := q⁻¹
  have hB : 2≤b := hb
  have b₀ : 0≤b := by linarith
  have b₁ : 1≤b := by linarith
  have hm' : (m:ℝ)≤b := hm
  have hn' : (n:ℝ)≤b := hn
  have hs : (n:ℝ)+1≤2*b := by linarith
  have h₃ : 2*(n:ℝ)+1≤3*b := by linarith
  have h₄ : 2+2*(n:ℝ)≤4*b := by linarith
  have hp : (priceC q)^2=(2:ℝ)^60*b^18 := by
    unfold priceC
    change ((2:ℝ)^30*b^9)^2=_
    simp only [mul_pow,←pow_mul]
  have h₄₂ := pow_le_pow_left₀ (by positivity : 0≤2+2*(n:ℝ)) h₄ 2
  have hF : firstC q a n≤24*(3*b)*((2:ℝ)^60*b^18)*a*(4*b)^2 := by
    rw [firstC,hp]
    refine mul_le_mul ?_ h₄₂ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num))
        (by positivity)) ha
  calc
    _≤4*b*(2*b)*(24*(3*b)*((2:ℝ)^60*b^18)*a*(4*b)^2) := by
      refine mul_le_mul ?_ hF (by unfold firstC; positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num)) hs (by positivity) (by positivity)
    _=(4*2*24*3*16*(2:ℝ)^60)*b^23*a := by ring
    _≤(2:ℝ)^74*b^23*a := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) ha
    _≤b^74*b^23*a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hB 74) (by positivity)) ha
    _=b^97*a := by rw [←pow_add]
    _≤b^100*a := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ b₁ (by decide : 97≤100)) ha

end
end ColdStartV13.VisitStackOriginalWPolynomial
#print axioms ColdStartV13.VisitStackOriginalWPolynomial.actual

namespace ColdStartV13.VisitStackOriginalWPhysicalSum
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitNativeChronologicalBridge (dArray full_energy dArray_slice)
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.VisitStackWholeTreeFirstTestedRow (firstC)
open scoped ENNReal BigOperators
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m

private theorem first_mono {q a : ℝ} (ha : 0≤a) {n N : ℕ} (hN : n≤N) :
    firstC q a n≤firstC q a N := by
  have hn : (n:ℝ)≤N := by exact_mod_cast hN
  unfold firstC
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) 2)
    (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hn])
      (by norm_num)) (sq_nonneg _)) ha

/-- Untouched array slots contribute exactly zero to the original
full W, because their literal physical output is unchanged. -/
theorem off (C : S≃S) (hC : Differentiable ℝ C) (k : Fin m)
    (hOff : ∀ y,readBlock k (C y).2=readBlock k y.2)
    (y : S) (b : Fin m→ℝ) (z : X) :
    readBlock k (dArray C y (lift b z)-lift b z)=0 := by
  let E := Equiv.refl S
  have hE : Differentiable ℝ E := differentiable_id
  have h := row_test C E hC hE k hOff y b z
  have hD : dArray E y=ContinuousLinearMap.id ℝ (ArraySpace m d) := by
    rw [dArray_slice E hE]
    exact fderiv_id
  rw [h,hD,ContinuousLinearMap.id_apply,sub_self,map_zero]

/-- Pay all ambient W coordinates with the common original retained
table price. Different physical ancestry lengths are allowed, and no
ambient column-to-operator norm shortcut loses a dimension factor. -/
theorem actual (m' : ℕ) {q a : ℝ} (hb : 2≤q⁻¹) (ha : 0≤a)
    (hm : (m:ℝ)≤q⁻¹) (hN : (m':ℝ)≤q⁻¹) (V : ArraySpace m d) (H : ℝ≥0∞)
    (hRow : ∀k : Fin m,∃ n≤m',
      ENNReal.ofReal (‖readBlock k V‖^2)≤
        ENNReal.ofReal (4*firstC q a n*((n:ℝ)+1))*H) :
    ENNReal.ofReal (‖V‖^2)≤ENNReal.ofReal (q⁻¹^100*a)*H := by
  let A := 4*firstC q a m'*((m':ℝ)+1)
  have hA : 0≤A := by dsimp only [A]; unfold firstC; positivity
  have ht (k : Fin m) : ENNReal.ofReal (‖readBlock k V‖^2)≤ENNReal.ofReal A*H := by
    obtain ⟨n,hn,h⟩ := hRow k
    have hn' : (n:ℝ)≤m' := by exact_mod_cast hn
    have hf : 0≤4*firstC q a m' := by
      apply mul_nonneg (by norm_num)
      unfold firstC
      exact mul_nonneg (mul_nonneg (by positivity) ha) (sq_nonneg _)
    have hM : 4*firstC q a n*((n:ℝ)+1)≤A :=
      mul_le_mul (mul_le_mul_of_nonneg_left (first_mono ha hn) (by norm_num))
        (add_le_add hn' le_rfl) (by positivity) hf
    exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hM) (by positivity))
  have hPrice := VisitStackOriginalWPolynomial.actual hb ha hm hN
  have hProd : (m:ℝ)*A≤q⁻¹^100*a := by
    calc
      _=4*(m:ℝ)*((m':ℝ)+1)*firstC q a m' := by dsimp only [A]; ring
      _≤_ := hPrice
  rw [full_energy,ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg ‖readBlock i V‖)]
  calc
    _≤∑ _ : Fin m,ENNReal.ofReal A*H := Finset.sum_le_sum (fun i _=>ht i)
    _=(m:ℝ≥0∞)*(ENNReal.ofReal A*H) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=ENNReal.ofReal ((m:ℝ)*A)*H := by
      rw [ENNReal.ofReal_mul (by positivity : 0≤(m:ℝ)),ENNReal.ofReal_natCast,mul_assoc]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hProd) (by positivity)

end
end ColdStartV13.VisitStackOriginalWPhysicalSum
#print axioms ColdStartV13.VisitStackOriginalWPhysicalSum.off
#print axioms ColdStartV13.VisitStackOriginalWPhysicalSum.actual

namespace ColdStartV13.VisitStackOriginalSelectedSharpWPointwise
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualLocalReadout)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (atNode)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitStackWholeTreeFirstTestedRow (firstC)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem regroup {q a c : ℝ} {n : ℕ} (ha : 0≤a) (hc : 0≤c) (hc₄ : c≤4) (G : ℝ≥0∞) :
    ENNReal.ofReal (firstC q a n*c)*(((n+1:ℕ):ℝ≥0∞)*G)≤
      ENNReal.ofReal (4*firstC q a n*((n:ℝ)+1))*G := by
  have h₀ : 0≤firstC q a n := by unfold firstC; positivity
  have hn : (0:ℝ)≤(n:ℝ)+1 := by positivity
  have hCast : (((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal ((n:ℝ)+1) := by
    calc
      _=ENNReal.ofReal (((n+1:ℕ):ℝ)) := (ENNReal.ofReal_natCast (n+1)).symm
      _=_ := congrArg ENNReal.ofReal (by simp only [Nat.cast_add,Nat.cast_one])
  calc
    _=(ENNReal.ofReal (firstC q a n*c)*(((n+1:ℕ):ℝ≥0∞)))*G := (mul_assoc _ _ _).symm
    _=ENNReal.ofReal ((firstC q a n*c)*((n:ℝ)+1))*G := by
      rw [hCast,←ENNReal.ofReal_mul (mul_nonneg h₀ hc)]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hc₄ h₀).trans_eq (mul_comm _ _)) hn)) (by positivity)

/-- Sharp W at the *actual* original selected preshear, for any
literal spatial vector and retained coefficient input. This is the
full weighted table callback (not an independently sampled path);
the root, both local ports and every untouched slot are covered. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (choice : D.ClockChoice) (ν : Measure X) [IsProbabilityMeasure ν] :
    let h := D.H-1
    let S := State d (M D.p h)
    ∀ (height : D.H=h+1) (C : S≃S) (E₀ : B D.p h d≃B D.p h d)
      (_hChart : C=native (E₀.trans (shearPack (1/2))))
      (_hDiff : Differentiable ℝ (native E₀)),
    (∀x : S,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x))) →
    (∀x : S,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x)) →
    (∀x : S,∀w : N D.p h,
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) →
    ∀ (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
      (b : Fin (M D.p h)→ℝ), (∑j,(b j)^2≤4) →
      let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
      let raw := (x,keep (select (p:=D.p) (h:=h)) y')
      let G := weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z))
      ENNReal.ofReal (‖dArray (native E₀) raw (lift b z)-lift b z‖^2)≤
        ENNReal.ofReal (D.q⁻¹^100*D.a)*G := by
  intro h S height C E₀ hChart hDiff hY hZ hRows x z y b hb y' raw G
  have hA : 90≤D.A := by have := D.hA; omega
  have hh : h≤D.k := (Nat.sub_le D.H 1).trans (show D.H≤D.k from Nat.div_le_self _ _)
  have ha := D.pars.1.le
  have hB : 0≤∑j,(b j)^2 := Finset.sum_nonneg (fun j _=>sq_nonneg (b j))
  have hQ : (2:ℝ)≤D.q⁻¹ := VisitTerminalRoughLagPolynomial.qInv_ge_two D
  have hK : (D.k:ℝ)≤D.q⁻¹ := VisitStackAuxiliaryBPActualGeometryPrice.k_le_qInv D
  have hM : (M D.p h:ℝ)≤D.q⁻¹ := (VisitTerminalRoughLagCard.actual D).1
  let V := dArray (native E₀) raw (lift b z)-lift b z
  refine VisitStackOriginalWPhysicalSum.actual D.k hQ ha hM hK V G ?_
  intro k
  by_cases hmk : ∃ j : Ix D.p h,slot j=k
  · obtain ⟨j,rfl⟩ := hmk
    cases j with
    | none =>
      refine ⟨0,Nat.zero_le _,?_⟩
      have h := VisitStackWholeTreePhysicalWRootTable.actual D height ht choice g₁ g₂ ν
        E₀ C hChart hDiff hY hZ x z y b
      have h' : ENNReal.ofReal (‖readBlock (slot none) V‖^2)≤
          ENNReal.ofReal (firstC D.q D.a 0*(∑j,(b j)^2))*((1:ℝ≥0∞)*G) := by
        rw [one_mul]
        exact h
      exact h'.trans (by simpa only [Nat.zero_add,Nat.cast_one] using
        (regroup (q:=D.q) (n:=0) ha hB hb G))
    | some j =>
      have loc (w : N D.p h) :
          ∃ n≤D.k,
            (ENNReal.ofReal (‖readBlock (slot (some (.inl w))) V‖^2)≤
              ENNReal.ofReal (4*firstC D.q D.a n*((n:ℝ)+1))*G) ∧
            (ENNReal.ofReal (‖readBlock (slot (some (.inr w))) V‖^2)≤
              ENNReal.ofReal (4*firstC D.q D.a n*((n:ℝ)+1))*G) := by
        let i := w.val.2.1
        let l := rayPath w.val
        have hi : i∈rootIndices D.p := w.property.2
        have hl : l.length<h := by simpa only [l,rayPath,List.length_ofFn] using w.property.1
        have hw : atNode i hi l hl=w := by
          apply key_injective
          change ComparisonTableTree.Frame.nodePath i (rayPath (rayAt i l hl.le))=
            ComparisonTableTree.Frame.nodePath i (rayPath w.val)
          rw [rayPath_rayAt]
        have hd : l.length+1≤h := by omega
        have hRead : ∀y : S,
            (peek (slot (some (.inl (atNode i hi l hl)))) (C y),
              peek (slot (some (.inr (atNode i hi l hl)))) (C y))=
            actualLocalReadout D.frame g₁ g₂ (atNode i hi l hl).val zeroGain
              (draw g₁ g₂ (pack D.p h d y)) := by simpa only [hw] using fun y=>hRows y w
        obtain ⟨_,_,e,_,_,heD,heI,hTape⟩ :=
          VisitStackOriginalPhysicalWBook.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode
            i i hi l hd zeroGain ν
        obtain ⟨R,P,hTag,hReal,hFib,hSmooth,hUnit,hWeight,_,hMix,he,hLeft,hRight⟩ :=
          VisitStackWholeTreeChronoTestedInput.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode
            i i hi l hd g₁ g₂ (1/2) zeroGain E₀ C hChart e hTape hRead
        have hLeft' := VisitStackWholeTreePhysicalWTableRow.actual D height i i hi l hd R P hTag hReal
          hFib hSmooth hUnit hWeight hMix e he heD heI (native E₀) hDiff
          (slot (some (.inl (atNode i hi l hl)))) hLeft ht choice zeroGain g₁ g₂ x z y b
        have hRight' := VisitStackWholeTreePhysicalWTableRow.actual D height i i hi l hd R P hTag hReal
          hFib hSmooth hUnit hWeight hMix e he heD heI (native E₀) hDiff
          (slot (some (.inr (atNode i hi l hl)))) hRight ht choice zeroGain g₁ g₂ x z y b
        rw [←hw]
        exact ⟨l.length+1,hd.trans hh,hLeft'.trans (regroup (q:=D.q) (n:=l.length+1) ha hB hb G),
          hRight'.trans (regroup (q:=D.q) (n:=l.length+1) ha hB hb G)⟩
      cases j with
      | inl w =>
        obtain ⟨n,hn,h,_⟩ := loc w
        exact ⟨n,hn,h⟩
      | inr w =>
        obtain ⟨n,hn,_,h⟩ := loc w
        exact ⟨n,hn,h⟩
  · have hOff : ∀y : S,readBlock k (native E₀ y).2=readBlock k y.2 :=
      VisitStackWholeTreeSlotCharts.off E₀ k (fun j hj=>hmk ⟨j,hj⟩)
    have h0 : readBlock k V=0 :=
      VisitStackOriginalWPhysicalSum.off (native E₀) hDiff k hOff raw b z
    refine ⟨0,Nat.zero_le _,?_⟩
    rw [h0]
    simp

end
end ColdStartV13.VisitStackOriginalSelectedSharpWPointwise
#print axioms ColdStartV13.VisitStackOriginalSelectedSharpWPointwise.actual
