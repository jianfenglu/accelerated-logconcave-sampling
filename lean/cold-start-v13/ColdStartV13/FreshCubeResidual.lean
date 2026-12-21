import ColdStartV13.FreshReadoutAlgebra
import ColdStartV13.FreshReadoutLoss

/-! Actual local affine coefficient = the six continuous primitive
readouts of the fitted source cube. Once the ideal center obeys the
same continuous read equation with exact forces and the primitive fit
has its six explicit errors, the previously checked ε₀⁹ nodal
residual is on the real coefficient matrix. -/
namespace ColdStartV13.FreshCubeResidual
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.Quadrature ColdStartV13.FreshReadoutAlgebra ColdStartV13.FreshReadoutLoss
open ColdStartV13.ImplicitRowMap
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

structure Primitives (V : Type*) where
  d₀ : V
  d₁ : V
  dv : V
  du : V
  gd : V
  zv : V

def primitives (p : ℕ) (R : ℝ) (F Fz : ℝ→ℝ→ℝ→V) (u v z : ℝ) : Primitives V where
  d₀ := ∫ y in (0:ℝ)..1, gradeWeight p R y • F 0 y (1/2)
  d₁ := ∫ y in (0:ℝ)..1, gradeWeight p R y • F u y (1/2)
  dv := ∫ y in (0:ℝ)..v, gradeWeight p R y • F u y z
  du := ∫ x in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • Fz x y (1/2)
  gd := (∫ x in (0:ℝ)..u, F x 0 (1/2))-(∫ x in (0:ℝ)..u, F x 1 (1/2))
  zv := (∫ x in (0:ℝ)..z, F u 0 x)-(∫ x in (0:ℝ)..(1/2), F u 0 x)

def rowRight (p : ℕ) (r R L : ℝ) (x W G : V) (i : Cube p) : V :=
  x+(r*tAt p R i) • W+(r*θAt p R L i) • G

def centerFromPrim (r t θ δ ψ : ℝ) (x W G : V) (D : Primitives V) : V :=
  localRead r t θ δ ψ x W G D.d₀ D.d₁ D.dv D.du D.gd D.zv

omit [CompleteSpace V] in
private def applyRow {p : ℕ} (c : Cube p→ℝ) (Q : Cube p→V) : V :=
  ∑ j, c j • Q j

omit [CompleteSpace V] in
private theorem applyRow_add {p : ℕ} (a b : Cube p→ℝ) (Q : Cube p→V) :
    applyRow (a+b) Q=applyRow a Q+applyRow b Q := by
  simp only [applyRow,Pi.add_apply,add_smul,Finset.sum_add_distrib]

omit [CompleteSpace V] in
private theorem applyRow_sub {p : ℕ} (a b : Cube p→ℝ) (Q : Cube p→V) :
    applyRow (a-b) Q=applyRow a Q-applyRow b Q := by
  simp only [applyRow,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

omit [CompleteSpace V] in
private theorem applyRow_smul {p : ℕ} (c : ℝ) (a : Cube p→ℝ) (Q : Cube p→V) :
    applyRow (c • a) Q=c • applyRow a Q := by
  simp only [applyRow,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

/-- All local cubic coefficients acting on the actual ideal force nodes.
No interpolation reproduction, coordinate ordering, or sign assumption
is needed at this step; the exact DCT rows proved it. -/
theorem source_fitted_row (p : ℕ) (r δ R L : ℝ) (x W G : V) (F : ℝ→ℝ→ℝ→V)
    (i : Cube p) :
    let u := node ((2^p)^2) i.1
    let v := node (2^p) i.2.1
    let z := node (2^p) i.2.2
    rowRight p r R L x W G i+(∑ j, coefficient p r δ R L i j • nodal p F j) =
      centerFromPrim r (tAt p R i) (θAt p R L i) δ (R^2/L) x W G
        (primitives p R (Qcube p F) (QcubeZ p F) u v z) := by
  intro u v z
  change rowRight p r R L x W G i+applyRow (coefficient p r δ R L i) (nodal p F) = _
  change rowRight p r R L x W G i+applyRow
    ((r*tAt p R i) • thetaW p r δ R L u v z +
      (r*θAt p R L i) • thetaG p r δ R L u z) (nodal p F) = _
  unfold thetaW thetaG
  simp only [applyRow_add,applyRow_sub,applyRow_smul]
  simp only [applyRow,dRow_read,zdRow_read,gRow_read,zRow_read,
    rowRight,centerFromPrim,localRead,primitives,smul_add,smul_sub]
  abel

/-- This is exactly the nodal residual required by
`FreshLocalCertificate.scheduled_local_center_and_clock`. -/
theorem source_residual_from_primitives (p : ℕ) (r δ R L e : ℝ) (x W G : V)
    (F Fz : ℝ→ℝ→ℝ→V) (Ystar : Cube p→V) (force : Cube p→V→V) (i : Cube p)
    (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ) (hψ : 0<R^2/L) (hψ1 : R^2/L≤1)
    (he : 0<e) (he4 : e≤1/4) (hδ8 : δ≤(e^8)⁻¹) (hδψ : δ/(R^2/L)≤(e^10)⁻¹)
    (ht : |tAt p R i|≤1) (hθ : |θAt p R L i|≤1)
    (hNodal : ∀ j, force j (Ystar j)=nodal p F j) :
    let u := node ((2^p)^2) i.1
    let v := node (2^p) i.2.1
    let z := node (2^p) i.2.2
    let P := primitives p R (Qcube p F) (QcubeZ p F) u v z
    let Q := primitives p R F Fz u v z
    Ystar i=centerFromPrim r (tAt p R i) (θAt p R L i) δ (R^2/L) x W G Q →
    ‖P.d₀-Q.d₀‖≤e^21 → ‖P.d₁-Q.d₁‖≤e^21 → ‖P.dv-Q.dv‖≤e^21 →
    ‖P.du-Q.du‖≤e^21 → ‖P.gd-Q.gd‖≤e^21 → ‖P.zv-Q.zv‖≤e^21 →
    ‖rowRight p r R L x W G i-(residual (coefficient p r δ R L) force Ystar) i‖≤e^9 := by
  intro u v z P Q hY h0 h1 hv hu hg hz
  change ‖rowRight p r R L x W G i-
    (Ystar i-∑ j, coefficient p r δ R L i j • force j (Ystar j))‖≤_
  simp_rw [hNodal]
  have hh : rowRight p r R L x W G i-(Ystar i-∑ j, coefficient p r δ R L i j • nodal p F j) =
      rowRight p r R L x W G i+(∑ j, coefficient p r δ R L i j • nodal p F j)-Ystar i := by abel
  rw [hh,source_fitted_row,hY]
  exact localRead_error hr hr1 ht hθ hδ hψ hψ1 he he4 hδ8 hδψ x W G _ _ _ _ _ _ _ _ _ _ _ _
    h0 h1 hv hu hg hz

end
end ColdStartV13.FreshCubeResidual

#print axioms ColdStartV13.FreshCubeResidual.source_fitted_row
#print axioms ColdStartV13.FreshCubeResidual.source_residual_from_primitives
