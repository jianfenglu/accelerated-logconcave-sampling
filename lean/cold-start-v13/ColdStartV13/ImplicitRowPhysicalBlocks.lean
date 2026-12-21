import ColdStartV13.ImplicitRowNormalizedBlocks
import ColdStartV13.ImplicitRowPhysicalScale

/-!
# Finite block row bound in physical units

The heterogeneous row tensor retains all physical input blocks.
The normalizing conjugacy uses h/b on inputs and h on outputs.
Thus an affine coefficient vector of Euclidean norm b becomes a
unit read, and every smoothing width at least h obeys the same
normalized force jet cap. The source h^(1-k)b^k rate is recovered.
-/

namespace ColdStartV13.ImplicitRowPhysicalBlocks

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowNormalizedBlocks
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget
open scoped ContDiff

noncomputable section
universe u

variable {B ι : Type u} {J M : Type*}
  [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype M]

/-- Actual physical rows expressed in input units h/b and output
units h, now with different full input and output spaces. -/
def unitBlockRows (Y : V (B×ι)→J→V ι) (x : V (B×ι))
    (h b : ℝ) (y : V (B×ι)) (j : J) : V ι :=
  h⁻¹ • Y (x+(h/b)•y) j

omit [DecidableEq B] [DecidableEq ι] in
theorem unitBlockRows_contDiff (Y : V (B×ι)→J→V ι) (hY : ContDiff ℝ ω Y)
    (x : V (B×ι)) (h b : ℝ) :
    ContDiff ℝ ω (unitBlockRows Y x h b) := by
  apply contDiff_pi.mpr
  intro j
  have hh : ContDiff ℝ ω (fun y : V (B×ι)=>x+(h/b)•y) := by fun_prop
  exact ((contDiff_pi.mp hY j).comp hh).const_smul h⁻¹

omit [DecidableEq B] [DecidableEq ι] in
theorem unit_block_equation (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V (B×ι)→J→V ι)
    (he : ∀ x i,Y x i-d x i=∑ j,A i j • f j (Y x j))
    (x : V (B×ι)) {h b : ℝ} (hh : 0<h) :
    ∀ y i,unitBlockRows Y x h b y i-unitBlockRows d x h b y i =
      ∑ j,A i j • unitForces f h j (unitBlockRows Y x h b y j) := by
  intro y i
  unfold unitBlockRows unitForces
  simp only [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,← smul_sub,he,smul_sum]
  exact sum_congr rfl (fun j _=>by simp only [mul_comm])

omit [DecidableEq B] [DecidableEq ι] in
/-- Rescaling coefficients of the scalar read is exactly the scalar
multiple of the physical linear map. -/
theorem scalarRead_scaled (β : ℝ) (η : B→ℝ) :
    scalarRead (ι:=ι) (fun q=>β*η q) = β • scalarRead η := by
  simp only [scalarRead,mul_smul,smul_sum]

omit [DecidableEq B] [DecidableEq ι] in
/-- Physical affine coefficient normalization includes the actual
shifted offset and the precise input limit h/b. -/
theorem unit_affineRead (η : B→ℝ) (z : V ι) (x : V (B×ι)) {h b : ℝ}
    (hh : 0<h) (hb : 0<b) (y : V (B×ι)) :
    h⁻¹ • affineRead η z (x+(h/b)•y) =
      affineRead (fun q=>b⁻¹*η q) (h⁻¹ • affineRead η z x) y := by
  have he : h⁻¹*(h/b)=b⁻¹ := by field_simp
  simp only [affineRead,map_add,map_smul,smul_add,smul_smul,he,scalarRead_scaled,smul_apply]
  abel

omit [DecidableEq B] in
theorem normalize_scalar_energy (η : B→ℝ) {b : ℝ} (hb : 0<b) (he : energy η≤b^2) :
    energy (fun q=>b⁻¹*η q) ≤ 1 := by
  simp only [energy,mul_pow,← mul_sum] at *
  calc
    _ ≤ (b⁻¹)^2*b^2 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by field_simp

omit [Fintype J] in
/-- The actual normalized force retains precisely the primitive
spatial tested cap after width normalization. -/
theorem unit_force_controls (f : J→V ι→V ι) (hf : ∀ j,ContDiff ℝ ω (f j))
    (j : J) (y : V ι) (n : ℕ) (hn : 0<n)
    {a h r : ℝ} (ha : 0≤a) (hh : 0<h) (hr : h≤r)
    (G : (PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ) (hG : ∀ s w,0≤G s w)
    (hS : allSplits (coeffTensor (jet (f j) y n)) (a*(2:ℝ)^n*r/r^n))
    (hT : allTests (coeffTensor (jet (f j) y n)) G (a*(2:ℝ)^n*r/r^n)) :
    allSplits (coeffTensor (jet (unitForces f h j) (h⁻¹ • y) n)) (a*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet (unitForces f h j) (h⁻¹ • y) n)) G (a*(2:ℝ)^n) := by
  have hU : unitForces f h j = rescale h⁻¹ h (f j) 0 := by
    funext s
    simp [unitForces,rescale]
  have hy : (0 : V ι)+h•(h⁻¹•y)=y := by simp [smul_smul,hh.ne']
  rw [hU,jet_rescale _ (hf j),hy,coeffTensor_smul]
  have hs := scaled_controls hS hT (show 0≤h⁻¹*h^n by positivity)
  have hb := normalized_force_scalar_cap ha hh hr hn
  refine ⟨fun p hp hn x y=>?_,fun s w=>?_⟩
  · exact (hs.1 p hp hn x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact (hs.2 s w).trans (mul_le_mul_of_nonneg_right hb (hG s w))

set_option maxHeartbeats 900000 in
/-- Full finite physical multiblock row coefficient estimate with the
actual scalar affine inputs and the widths r_j≥h. Primitive smooth
force split/test estimates and spatial Hessian Gram hypotheses are
the only derivative inputs. Multiply Taylor coefficients by n! to
obtain the manuscript's unnormalized Fréchet derivative bound. -/
theorem finite_physical_block_rows
    (out : B) (A : J→J→ℝ) (f : J→V ι→V ι) (Y : V (B×ι)→J→V ι)
    (η : J→B→ℝ) (z : J→V ι) (hY : ContDiff ℝ ω Y) (hf : ∀ j,ContDiff ℝ ω (f j))
    (he : ∀ x i,Y x i-affineRead (η i) (z i) x=∑ j,A i j • f j (Y x j))
    (x : V (B×ι)) {a L h b : ℝ} (ha : 0≤a) (hL : 0≤L) (hsmall : a*L≤1/8)
    (hh : 0<h) (hb : 0<b) (r : J→ℝ) (hr : ∀ j,h≤r j)
    (hrow : ∀ i,∑ j,|A i j|≤L) (hη : ∀ j,energy (η j)≤b^2)
    (U : J→V ι→L[ℝ] V M) (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    (hGram : ∀ i w,∑ j, |A i j| * gramEnergy (U j) w ≤ L*H w)
    {m : ℝ} (hm : 0<m)
    (hCoerc : ∀ w : B×ι→ℝ,m*Real.sqrt (energy w) ≤ Real.sqrt (blockReference H w))
    (hForce : ∀ j n,0<n →
      allSplits (coeffTensor (jet (f j) (Y x j) n)) (a*(2:ℝ)^n*r j/(r j)^n) ∧
      allTests (coeffTensor (jet (f j) (Y x j) n)) (fun _ w=>Real.sqrt (gramEnergy (U j) w))
        (a*(2:ℝ)^n*r j/(r j)^n))
    {n : ℕ} (hn : 0<n) :
    (a*L)*(8*b)^n*h/h^n ∈ budgetSet
      (fun i=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun w=>Y w i-affineRead (η i) (z i) w) x n)))
      (fun _ w=>Real.sqrt (blockReference H w)) := by
  let d := fun w i=>affineRead (η i) (z i) w
  let η0 := fun j q=>b⁻¹*η j q
  let z0 := fun j=>h⁻¹ • d x j
  let Y0 := unitBlockRows Y x h b
  let f0 := unitForces f h
  let d0 := fun y j=>affineRead (η0 j) (z0 j) y
  have hd0 : unitBlockRows d x h b=d0 := by
    funext y j
    exact unit_affineRead (η j) (z j) x hh hb y
  have hY0 := unitBlockRows_contDiff Y hY x h b
  have hf0 (j : J) : ContDiff ℝ ω (f0 j) := by
    have hsm : ContDiff ℝ ω (fun w : V ι=>h•w) := by fun_prop
    exact ((hf j).comp hsm).const_smul h⁻¹
  have hEq : ∀ y i,Y0 y i-d0 y i=∑ j,A i j • f0 j (Y0 y j) := by
    rw [← hd0]
    exact unit_block_equation A f Y d he x (b:=b) hh
  have hF0 (j : J) (k : ℕ) (hk : 0<k) :
      allSplits (coeffTensor (jet (f0 j) (Y0 0 j) k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (jet (f0 j) (Y0 0 j) k))
        (fun _ w=>Real.sqrt (gramEnergy (U j) w)) (a*(2:ℝ)^k) := by
    have he : Y0 0 j=h⁻¹ • Y x j := by simp [Y0,unitBlockRows]
    rw [he]
    exact unit_force_controls f hf j (Y x j) k hk ha hh (hr j) _
      (fun _ _=>Real.sqrt_nonneg _) (hForce j k hk).1 (hForce j k hk).2
  have hBlock0 := finite_normalized_physical_rows out A f0 Y0 η0 z0 hY0 hf0 hEq 0
    ha hL hsmall hrow (fun j=>normalize_scalar_energy (η j) hb (hη j))
    U H hH hGram hm hCoerc hF0 hn
  let Ya := liftRows out Y
  let da := liftRows out d
  have hdC : ContDiff ℝ ω d := by
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ω (fun v=>scalarRead (ι:=ι) (η j) v+z j)
    exact (scalarRead (ι:=ι) (η j)).contDiff.add contDiff_const
  have hYa := liftRows_contDiff out Y hY
  have hda := liftRows_contDiff out d hdC
  have hYL : unitRows Ya x h b=liftRows out Y0 := by
    funext y j; simp [Ya,Y0,liftRows,unitRows,unitBlockRows]
  have hdL : unitRows da x h b=liftRows out d0 := by
    rw [← hd0]
    funext y j; simp [da,liftRows,unitRows,unitBlockRows]
  have hd0C : ContDiff ℝ ω d0 := hd0 ▸ unitBlockRows_contDiff d hdC x h b
  have hJet (Y' d' : V (B×ι)→J→V ι) (hYa' : ContDiff ℝ ω Y') (hda' : ContDiff ℝ ω d')
      (x' : V (B×ι)) (i : J) :
      rowTensor (liftRows out Y') (liftRows out d') x' n i =
        padTensor (rowEmbedding out n) (mixedCoeff (jet (fun w=>Y' w i-d' w i) x' n)) := by
    unfold rowTensor
    have hDiff : (fun w=>liftRows out Y' w i-liftRows out d' w i) =
      includeBlock out ∘ fun w=>Y' w i-d' w i := by
      funext w
      simp [liftRows,map_sub,Function.comp_apply]
    rw [hDiff]
    exact lifted_output_coeffTensor out _ ((contDiff_pi.mp hYa' i).sub (contDiff_pi.mp hda' i)) x' n
  have hu : (a*L)*(8:ℝ)^n ∈ budgetSet
      (rowTensor (unitRows Ya x h b) (unitRows da x h b) 0 n)
      (fun _ w=>Real.sqrt (blockReference H w)) := by
    rw [hYL,hdL,funext (hJet Y0 d0 hY0 hd0C 0)]
    exact hBlock0
  have hp := physical_row_budget_of_unit Ya da x hh hb hYa hda
    (fun w=>Real.sqrt (blockReference H w)) n hu
  change _ ∈ budgetSet _ _ at hp
  rw [show rowTensor Ya da x n = _ from funext (hJet Y d hY hdC x)] at hp
  exact hp

end
end ColdStartV13.ImplicitRowPhysicalBlocks
