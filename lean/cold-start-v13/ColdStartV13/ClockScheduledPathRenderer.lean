import ColdStartV13.ClockActualPathLengthMeasurable
import ColdStartV13.ClockScheduledTableAddresses
import ColdStartV13.ScheduledComparisonLaw
import ColdStartV13.InitialBlockCoordinates
import ColdStartV13.LocalResidualNodes

/-! Actual initial fitted primitive and physical chronological node renderers
for every fixed path. All gains and chosen local clock times are parameters;
the raw observed array is retained and the independent spare is not read. -/
namespace ColdStartV13.ClockScheduledPathRenderer
open MeasureTheory ProbabilityTheory Set Finset
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureError
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.InitialBlockCoordinates ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonImpulseGrowth
open scoped ENNReal ContDiff
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p : ℕ} {q L : ℝ}

/-- The unscaled physical B_(v/2), even when v=0. -/
def initialWeight (p : ℕ) (v : ℝ) (j : Clock p) : ℝ :=
  if h : j.val < order (gridN p)+1 then
    -(1/2:ℝ)*(∫ w in (0:ℝ)..v, (weightedFit (gridN p) (2^p) (Pi.single ⟨j.val,h⟩ 1)).eval w)
  else 0

theorem initialWeight_scaled (p : ℕ) (v : ℝ) (i : Clock p) :
    (v/2)*initialWeight p v i = rootCoeff p v i := by
  unfold initialWeight rootCoeff
  split <;> simp [InitialRow.coeff]; ring

structure Reads (p : ℕ) (Y E : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Z : Y→L[ℝ]E
  W : List (Edge p)→Y→L[ℝ]E
  G : List (Edge p)→Y→L[ℝ]E

inductive Slot (p : ℕ) (Y E : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  | raw (proj : Y→L[ℝ]E)
  | initial (v : ℝ)
  | endpoint
  | localW (i : Clock p) (path : List (Clock p)) (u v z : ℝ)
  | localG (i : Clock p) (path : List (Clock p)) (u z : ℝ)

variable (F : Frame p q L E) (R : Reads p Y E)

def initialB (v : ℝ) (xy : E×Y) : E := R.Z xy.2 +
  ∑ j, initialWeight p v j • F.force (rootRadius p j) (F.rootSolve xy.1 (R.Z xy.2) j)

theorem initial_at_node (xy : E×Y) (i : Clock p) :
    xy.1+(node ((2^p)^2) i/2) • initialB F R (node ((2^p)^2) i) xy =
      F.rootSolve xy.1 (R.Z xy.2) i := by
  rw [F.rootSolve_eq _ _ i]
  simp only [initialB,smul_add,Finset.smul_sum,smul_smul,initialWeight_scaled,rootRight,rootMatrix]
  abel

def inputs (i : Clock p) (path : List (Clock p)) (xy : E×Y) : E×(E×E) :=
  (F.physicalCenter xy.1 (R.Z xy.2) (fun w => R.W w xy.2) (fun w => R.G w xy.2) i path,
    R.W (nodePath i path) xy.2, R.G (nodePath i path) xy.2)

def force (i : Clock p) (path : List (Clock p)) (xy : E×Y) (j : Cube p) : E :=
  let r := radius q i path
  let hr := radius_bounds F.q_pos F.q_ceil i path
  let a := inputs F R i path xy
  F.force (r*scale p (q^2) L j) (F.localSolve r hr.1 hr.2 a.1 a.2.1 a.2.2 j)

def render : Slot p Y E→E×Y→E
  | .raw proj, xy => proj xy.2
  | .initial v, xy => initialB F R v xy
  | .endpoint, xy => initialBlock F (xy.1,R.Z xy.2)
  | .localW i path u v z, xy => R.W (nodePath i path) xy.2 +
      ∑ j,thetaW p (radius q i path) (1/2) (q^2) L u v z j • force F R i path xy j
  | .localG i path u z, xy => R.G (nodePath i path) xy.2 +
      ∑ j,thetaG p (radius q i path) (1/2) (q^2) L u z j • force F R i path xy j

theorem actual_local_grid_center (xy : E×Y) (i : Clock p) (path : List (Clock p)) (j : Cube p) :
    let r := radius q i path
    let hr := radius_bounds F.q_pos F.q_ceil i path
    let a := inputs F R i path xy
    let u := node ((2^p)^2) j.1
    let v := node (2^p) j.2.1
    let z := node (2^p) j.2.2
    a.1+(r*tAt p (q^2) j) • render F R (.localW i path u v z) xy+
      (r*θAt p (q^2) L j) • render F R (.localG i path u z) xy =
        F.localSolve r hr.1 hr.2 a.1 a.2.1 a.2.2 j := by
  intro r hr a u v z
  let f := force F R i path xy
  rw [F.localSolve_eq _ _ _ _ _ _ j]
  change a.1+(r*tAt p (q^2) j) • (a.2.1+∑ k,thetaW p r (1/2) (q^2) L u v z k • f k)+
    (r*θAt p (q^2) L j) • (a.2.2+∑ k,thetaG p r (1/2) (q^2) L u z k • f k)=
    (a.1+(r*tAt p (q^2) j) • a.2.1+(r*θAt p (q^2) L j) • a.2.2)+
      ∑ k,((r*tAt p (q^2) j)*thetaW p r (1/2) (q^2) L u v z k+
        (r*θAt p (q^2) L j)*thetaG p r (1/2) (q^2) L u z k) • f k
  simp only [smul_add,Finset.smul_sum,smul_smul,add_smul,Finset.sum_add_distrib]
  abel

theorem actual_local_output (xy : E×Y) (i : Clock p) (path : List (Clock p)) (u : ℝ) :
    let hr := radius_bounds F.q_pos F.q_ceil i path
    render F R (.localW i path u 1 (1/2)) xy = fittedC F hr.1 hr.2 u (inputs F R i path xy) := rfl

theorem force_continuous (i : Clock p) (path : List (Clock p)) (j : Cube p) :
    Continuous (fun xy : E×Y => force F R i path xy j) := by
  let x := ContinuousLinearMap.fst ℝ E Y
  let y := ContinuousLinearMap.snd ℝ E Y
  have hC := F.physicalCenter_lipschitz x.lipschitzWith (R.Z.lipschitzWith.comp y.lipschitzWith)
    (fun k => ⟨_,(R.W k).lipschitzWith.comp y.lipschitzWith⟩)
    (fun k => ⟨_,(R.G k).lipschitzWith.comp y.lipschitzWith⟩) i path
  obtain ⟨_,hcenter⟩ := hC
  let r := radius q i path
  let hr := radius_bounds F.q_pos F.q_ceil i path
  obtain ⟨_,hd⟩ := localRight_lipschitz p q L r hcenter
    ((R.W (nodePath i path)).lipschitzWith.comp y.lipschitzWith) ((R.G (nodePath i path)).lipschitzWith.comp y.lipschitzWith)
  have hs := solve_lipschitz _ _ (F.local_force_lip hr.1 hr.2) (F.local_row r hr.1 hr.2) F.local_contract
  exact ((F.local_force_lip hr.1 hr.2 j).comp ((pi_eval_lipschitz j).comp (hs.comp hd))).continuous

theorem render_continuous (hp : 1≤p) (j : Slot p Y E) : Continuous (render F R j) := by
  cases j with
  | raw proj => exact proj.continuous.comp continuous_snd
  | initial v =>
    change Continuous (fun xy : E×Y => R.Z xy.2+∑ j,initialWeight p v j •
      F.force (rootRadius p j) (F.rootSolve xy.1 (R.Z xy.2) j))
    apply (R.Z.continuous.comp continuous_snd).add
    apply continuous_finsetSum
    intro j _
    have h := F.physicalForce_lipschitz (ContinuousLinearMap.fst ℝ E Y).lipschitzWith
      (R.Z.lipschitzWith.comp (ContinuousLinearMap.snd ℝ E Y).lipschitzWith)
      (fun k => ⟨_,(R.W k).lipschitzWith.comp (ContinuousLinearMap.snd ℝ E Y).lipschitzWith⟩)
      (fun k => ⟨_,(R.G k).lipschitzWith.comp (ContinuousLinearMap.snd ℝ E Y).lipschitzWith⟩) j []
    obtain ⟨_,hC⟩ := h
    have hR : Continuous (fun w : E×Y => F.force (rootRadius p j) (F.rootSolve w.1 (R.Z w.2) j)) := by
      convert hC.continuous using 1
      ext w
      simp [physicalForce,radius,physicalCenter]
    exact hR.const_smul _
  | endpoint =>
    exact ((continuous_snd.sub (rootCorrection_lipschitz F hp).continuous).comp
      (continuous_fst.prodMk (R.Z.continuous.comp continuous_snd)))
  | localW i path u v z =>
    apply ((R.W (nodePath i path)).continuous.comp continuous_snd).add
    exact continuous_finsetSum _ fun j _ => (force_continuous F R i path j).const_smul _
  | localG i path u z =>
    apply ((R.G (nodePath i path)).continuous.comp continuous_snd).add
    exact continuous_finsetSum _ fun j _ => (force_continuous F R i path j).const_smul _

section Price
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockActualPathLengthMeasurable ColdStartV13.ClockActualSurvivalRows
open ColdStartV13.VisitActualPriceFrame
variable {I T : Type*} [Fintype I] [Fintype T]
variable {Y' : Type*} [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [CompleteSpace Y']
  [FiniteDimensional ℝ Y'] [MeasurableSpace Y'] [BorelSpace Y']
local notation "X" => V I

def clippedLength (s : ℝ) : ℝ := max 0 (min s (1/16))

theorem clipped_eq {s : ℝ} (hs : s∈Set.Ioo (0:ℝ) (1/16)) : clippedLength s=s := by
  unfold clippedLength
  rw [min_eq_left hs.2.le,max_eq_right hs.1.le]

def amplitude (b s : ℝ) : ℝ := clippedLength s*b

theorem amplitude_bound {b : ℝ} (hb : b^2≤2) (s : ℝ) : (amplitude b s)^2≤1/128 := by
  have h₀ : 0≤clippedLength s := le_max_left _ _
  have h₁ : clippedLength s≤1/16 := max_le (by norm_num) (min_le_right _ _)
  have h := mul_le_mul (pow_le_pow_left₀ h₀ h₁ 2) hb (sq_nonneg _) (by norm_num)
  simpa only [amplitude,mul_pow] using h.trans_eq (by norm_num : ((1/16:ℝ)^2*2)=1/128)

theorem primitive_K_measurable (F : Frame p q L X) (hp : 1≤p) (R : Reads p Y' X)
    (slots : T→Slot p Y' X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (J : X→L[ℝ]Y') (b : ℝ) (hb : b^2≤2)
    {κ a : ℝ} (hk : 1≤κ) (ha : 0<a) {U : X→ℝ}
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1) (bits : ℕ) :
    let hW := (path_potential_regular hk ha hd hU hsc hLip x₀ hmode).1
    Measurable (fun s => (phasePrices Λ J (amplitude b s) hW
      (fun x y i => render F R (slots i) (x,y)) bits).2) := by
  apply K_j_length_measurable Λ (fun _ => J) (J.continuous.measurable.comp measurable_snd)
    (J.adjoint.continuous.measurable.comp measurable_snd) (amplitude b)
    (by unfold amplitude clippedLength; fun_prop) (amplitude_bound hb)
    hk ha hU hsc hLip x₀ hmode d hd (fun _ x y i => render F R (slots i) (x,y)) _ bits
  let v := fun z : (ℝ×X)×Y' => (z.1.2,z.2)
  have hv : Measurable v := measurable_fst.snd.prodMk measurable_snd
  apply measurable_fst.snd.add
  apply Finset.measurable_sum
  intro i _
  exact ((render_continuous F R hp (slots i)).measurable.comp hv).const_smul (d i)

end Price


end
end ColdStartV13.ClockScheduledPathRenderer
