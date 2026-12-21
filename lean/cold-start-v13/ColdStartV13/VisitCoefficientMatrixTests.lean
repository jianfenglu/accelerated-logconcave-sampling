import ColdStartV13.VisitCoefficientPricedTests
import ColdStartV13.ClockFittedAllSlots
/-! Read a marked derivative contraction as its literal matrix Hilbert-Schmidt
sum. In particular the sum over output coordinates entails no cardinality loss. -/
namespace ColdStartV13.VisitCoefficientMatrixTests
open Finset
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.CumulantMajorant ColdStartV13.GainAxisWeightedInverse
open private hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
abbrev One := (PUnit : Type)
def dif : Slots One := .inl (.inl PUnit.unit)
def out : Slots One := .inl (.inr PUnit.unit)
def inp : Slots One := .inr PUnit.unit
def coOut : {s : Slots One // s≠dif} := ⟨out,by decide⟩
def coInp : {s : Slots One // s≠dif} := ⟨inp,by decide⟩

def remaining : ({s : Slots One // s≠dif}→I) ≃ I×I where
  toFun f := (f coOut,f coInp)
  invFun u s := if s.1=out then u.1 else u.2
  left_inv f := by
    funext s
    rcases s with ⟨((⟨⟩|⟨⟩)|⟨⟩),hs⟩
    · exact (hs rfl).elim
    · simp [out,coOut]
    · simp [out,coInp,inp]
  right_inv u := by simp [coOut,coInp,inp,out]

omit [DecidableEq I] in
theorem hs_squared {A : Type} [Fintype A] (T : Tensor A I) :
    hsNorm T ^ 2 = ∑ x, T x^2 := by
  rw [hsNorm,hsArray_eq_norm,energy,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem basis_apply (w : W) (L : W→L[ℝ]ℝ) : (∑ k,w k*L (basisDir k))=L w := by
  let b := EuclideanSpace.basisFun I ℝ
  have hrep : w=∑ i,w i • b i := by simpa only [b,EuclideanSpace.basisFun_repr] using (b.sum_repr w).symm
  conv_rhs => rw [hrep]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl;intro k _
  rw [show b k=basisDir k from EuclideanSpace.basisFun_apply _ _ _]

theorem first_test (F : W→Op) (x w : W) (a : {s : Slots One // s≠dif}→I) :
    testAt (matrixTensor (b1 F x)) dif w a = entry (d F x w) (a coOut) (a coInp) := by
  let L := ((EuclideanSpace.proj (a coOut) : W→L[ℝ]ℝ).comp
    ((ContinuousLinearMap.apply ℝ W (basisDir (a coInp))).comp (fderiv ℝ F x)))
  have h := basis_apply w L
  change (∑ k,w k * _) = _
  convert h using 1
  · apply sum_congr rfl;intro k _
    simp [matrixTensor,b1,dif,out,inp,coOut,coInp,L,entry,d]
  · rfl

theorem first_HS (F : W→Op) (x w : W) :
    (∑ i,∑ j,(entry (d F x w) i j)^2) =
      hsNorm (testAt (matrixTensor (b1 F x)) dif w)^2 := by
  classical
  rw [hs_squared]
  simp_rw [first_test]
  have h := (remaining (I:=I)).sum_comp (fun k : I×I => (entry (d F x w) k.1 k.2)^2)
  rw [Fintype.sum_prod_type] at h
  convert! h.symm using 2
  congr 1
  exact Subsingleton.elim _ _

theorem first_physical_charge (F : W→Op) (x w : W) (H : (I→ℝ)→ℝ) (p t : ℝ)
    (hb : Bound (b1 F x) H p t) :
    (∑ i,∑ j,(entry (d F x w) i j)^2) ≤ t^2*(H w)^2 := by
  rw [first_HS]
  simpa only [mul_pow] using
    pow_le_pow_left₀ (show 0≤hsNorm (testAt (matrixTensor (b1 F x)) dif w) from Real.sqrt_nonneg _)
      (hb.2 dif w) 2
abbrev Two := One⊕One
def d2 : Slots Two := .inl (.inl (.inr PUnit.unit))
def d1 : Slots Two := .inl (.inl (.inl PUnit.unit))
def o2 : Slots Two := .inl (.inr PUnit.unit)
def i2 : Slots Two := .inr PUnit.unit
def coD : {s : Slots Two // s≠d2} := ⟨d1,by decide⟩
def coO : {s : Slots Two // s≠d2} := ⟨o2,by decide⟩
def coI : {s : Slots Two // s≠d2} := ⟨i2,by decide⟩
def remaining₂ : ({s : Slots Two // s≠d2}→I) ≃ I×(I×I) where
  toFun f := (f coD,f coO,f coI)
  invFun u s := if s.1=d1 then u.1 else if s.1=o2 then u.2.1 else u.2.2
  left_inv f := by
    funext s
    rcases s with ⟨(((⟨⟩|⟨⟩)|⟨⟩)|⟨⟩),hs⟩
    · simp [d1,coD]
    · exact (hs rfl).elim
    · simp [d1,o2,coO]
    · simp [d1,o2,i2,coI]
  right_inv u := by simp [d1,o2,i2,coD,coO,coI]

theorem second_test (F : W→Op) (x w : W) (a : {s : Slots Two // s≠d2}→I) :
    testAt (matrixTensor (b2 F x)) d2 w a =
      entry (dd F x (basisDir (a coD)) w) (a coO) (a coI) := by
  let L := ((EuclideanSpace.proj (a coO) : W→L[ℝ]ℝ).comp
    ((ContinuousLinearMap.apply ℝ W (basisDir (a coI))).comp (fderiv ℝ (fun t => d F t (basisDir (a coD))) x)))
  have h := basis_apply w L
  change (∑ k,w k * _) = _
  convert h using 1
  · apply sum_congr rfl;intro k _
    simp [matrixTensor,b2,d2,d1,o2,i2,coD,coO,coI,L,entry,dd,d]
  · rfl

theorem second_HS (F : W→Op) (x w : W) :
    (∑ k,∑ i,∑ j,(entry (dd F x (basisDir k) w) i j)^2) =
      hsNorm (testAt (matrixTensor (b2 F x)) d2 w)^2 := by
  classical
  rw [hs_squared]
  simp_rw [second_test]
  have h := (remaining₂ (I:=I)).sum_comp (fun p : I×(I×I) =>
    (entry (dd F x (basisDir p.1) w) p.2.1 p.2.2)^2)
  simp only [Fintype.sum_prod_type] at h
  convert! h.symm using 2
  congr 1
  exact Subsingleton.elim _ _

theorem second_physical_charge (F : W→Op) (x w : W) (H : (I→ℝ)→ℝ) (p t : ℝ)
    (hb : Bound (b2 F x) H p t) :
    (∑ k,∑ i,∑ j,(entry (dd F x (basisDir k) w) i j)^2) ≤ t^2*(H w)^2 := by
  rw [second_HS]
  simpa only [mul_pow] using
    pow_le_pow_left₀ (show 0≤hsNorm (testAt (matrixTensor (b2 F x)) d2 w) from Real.sqrt_nonneg _)
      (hb.2 d2 w) 2

abbrev Zero := (PEmpty : Type)
def i0 : Slots Zero := .inr PUnit.unit
def o0 : Slots Zero := .inl (.inr PUnit.unit)
def coO₀ : {s : Slots Zero // s≠i0} := ⟨o0,by decide⟩

def remaining₀ : ({s : Slots Zero // s≠i0}→I) ≃ I where
  toFun a := a coO₀
  invFun i := fun _ => i
  left_inv a := by
    funext s
    rcases s with ⟨((v|⟨⟩)|⟨⟩),hs⟩
    · exact v.elim
    · rfl
    · exact (hs rfl).elim
  right_inv _ := rfl

theorem value_test (F : W→Op) (x w : W) (a : {s : Slots Zero // s≠i0}→I) :
    testAt (matrixTensor (b0 F x)) i0 w a = F x w (a coO₀) := by
  let L := (EuclideanSpace.proj (a coO₀) : W→L[ℝ]ℝ).comp (F x)
  have h := basis_apply w L
  change (∑ k,w k * _) = _
  convert h using 1
  · apply sum_congr rfl;intro k _
    simp [matrixTensor,b0,i0,o0,coO₀,L,entry]
  · rfl

theorem value_HS (F : W→Op) (x w : W) :
    (∑ i,(F x w i)^2) = hsNorm (testAt (matrixTensor (b0 F x)) i0 w)^2 := by
  classical
  rw [hs_squared]
  simp_rw [value_test]
  have h := (remaining₀ (I:=I)).sum_comp (fun i => (F x w i)^2)
  convert! h.symm using 2
  congr 1
  exact Subsingleton.elim _ _

def i1 : Slots One := .inr PUnit.unit
def coD₁ : {s : Slots One // s≠i1} := ⟨dif,by decide⟩
def coO₁ : {s : Slots One // s≠i1} := ⟨out,by decide⟩
def remainingIn : ({s : Slots One // s≠i1}→I) ≃ I×I where
  toFun f := (f coD₁,f coO₁)
  invFun p s := if s.1=dif then p.1 else p.2
  left_inv f := by
    funext s
    rcases s with ⟨((⟨⟩|⟨⟩)|⟨⟩),hs⟩
    · simp [dif,coD₁]
    · simp [dif,out,coO₁]
    · exact (hs rfl).elim
  right_inv p := by simp [coD₁,coO₁,dif,out]

theorem input_jet_test (F : W→Op) (x w : W) (a : {s : Slots One // s≠i1}→I) :
    testAt (matrixTensor (b1 F x)) i1 w a = (d F x (basisDir (a coD₁)) w) (a coO₁) := by
  let L := (EuclideanSpace.proj (a coO₁) : W→L[ℝ]ℝ).comp (d F x (basisDir (a coD₁)))
  have h := basis_apply w L
  change (∑ k,w k * _) = _
  convert h using 1
  · apply sum_congr rfl;intro k _
    simp [matrixTensor,b1,i1,out,dif,coO₁,coD₁,L,entry]
  · rfl

theorem input_jet_HS (F : W→Op) (x w : W) :
    (∑ k,∑ i,((d F x (basisDir k) w) i)^2) = hsNorm (testAt (matrixTensor (b1 F x)) i1 w)^2 := by
  classical
  rw [hs_squared]
  simp_rw [input_jet_test]
  have h := (remainingIn (I:=I)).sum_comp (fun p : I×I => ((d F x (basisDir p.1) w) p.2)^2)
  rw [Fintype.sum_prod_type] at h
  convert! h.symm using 2
  congr 1
  exact Subsingleton.elim _ _

theorem all_four_charges (F : W→Op) (x w : W) (H : (I→ℝ)→ℝ) (p t : ℝ)
    (h0 : Bound (b0 F x) H p t) (h1 : Bound (b1 F x) H p t) (h2 : Bound (b2 F x) H p t) :
    (∑ i,(F x w i)^2) +
      (∑ k,∑ i,((d F x (basisDir k) w) i)^2) +
      (∑ i,∑ j,(entry (d F x w) i j)^2) +
      (∑ k,∑ i,∑ j,(entry (dd F x (basisDir k) w) i j)^2) ≤ 4*t^2*(H w)^2 := by
  have hA := pow_le_pow_left₀ (show 0≤hsNorm (testAt (matrixTensor (b0 F x)) i0 w) from Real.sqrt_nonneg _) (h0.2 i0 w) 2
  have hB := pow_le_pow_left₀ (show 0≤hsNorm (testAt (matrixTensor (b1 F x)) i1 w) from Real.sqrt_nonneg _) (h1.2 i1 w) 2
  rw [←value_HS,mul_pow] at hA
  rw [←input_jet_HS,mul_pow] at hB
  linarith only [hA,hB,first_physical_charge F x w H p t h1,second_physical_charge F x w H p t h2]

def fourCost (F : W→Op) (x w : W) :=
  (∑ i,(F x w i)^2) + (∑ k,∑ i,((d F x (basisDir k) w) i)^2) +
  (∑ i,∑ j,(entry (d F x w) i j)^2) + (∑ k,∑ i,∑ j,(entry (dd F x (basisDir k) w) i j)^2)

end
end ColdStartV13.VisitCoefficientMatrixTests
#print axioms ColdStartV13.VisitCoefficientMatrixTests.first_physical_charge
#print axioms ColdStartV13.VisitCoefficientMatrixTests.second_physical_charge
#print axioms ColdStartV13.VisitCoefficientMatrixTests.all_four_charges
