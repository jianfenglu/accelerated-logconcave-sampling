import ColdStartV13.VisitStackAuxiliaryVectorMotion
import ColdStartV13.VisitStackAuxiliaryCubeDirectional
import ColdStartV13.VisitStackAuxiliaryCubeAtChart
import ColdStartV13.VisitStackAuxiliaryBareEuclidean
import ColdStartV13.VisitStackAuxiliaryCeiling

namespace ColdStartV13.VisitStackAuxiliaryBareGridPoint
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientLocalPolynomial ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientNativeSpeeds
open ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitStackAuxiliaryBareGeometry ColdStartV13.VisitStackAuxiliaryBareEuclidean
open ColdStartV13.VisitStackAuxiliaryVectorMotion ColdStartV13.VisitStackAuxiliaryCubeDirectional
open ColdStartV13.VisitStackAuxiliaryCubeAtChart ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalBareFrozenPrice
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.VisitCoefficientLocalBareBill ColdStartV13.VisitStackScheduledReference
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitStackAuxiliaryCeiling ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff BigOperators ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def pairTimes {p : ℕ} (u : Times) : Option (Cube p)→Times
  | none=>u
  | some j=>boxNode j

def pairG₁ {p : ℕ} (q : ℝ) : Option (Cube p)→ℝ
  | none=>0
  | some j=>tAt p (q^2) j

def pairG₂ {p : ℕ} (q L : ℝ) : Option (Cube p)→ℝ
  | none=>0
  | some j=>θAt p (q^2) L j

theorem pair_disk (C : Data d) (k : Option (Cube C.p)) :
    (pairG₁ C.q k)^2+(pairG₂ C.q C.L k)^2<1 := by
  cases k with
  | none=>norm_num [pairG₁,pairG₂]
  | some j=>
    have h := (geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j).radial_bounds
    have hS := scale_bounds (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
    have hEq : (scale C.p (C.q^2) C.L j)^2=
        1-(tAt C.p (C.q^2) j)^2-(θAt C.p (C.q^2) C.L j)^2 := h.1
    change (tAt C.p (C.q^2) j)^2+(θAt C.p (C.q^2) C.L j)^2<1
    nlinarith only [hEq,sq_pos_of_pos hS.1]

theorem directional (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (k : Option (Cube C.p)) (u : Times) (x : X) (b : B) (v : X)
    (θ : X→B≃ᵐB) (hθ : ∀x z,θ x z=z+correction C.frame hr hr₁ (pairTimes u k) x z) :
    let μ := gibbs (scaledPotential C.U C.a)
    let g₁ := pairG₁ C.q k
    let g₂ := pairG₂ C.q C.L k
    let Q := meanForce μ (scaledPotential C.U C.a) (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ (scaledPotential C.U C.a) r x
    let E := tableEnergy μ C.frame hr hr₁ x (WithLp.toLp 2 b) v
    ‖fderiv ℝ (preadjoint r g₁ g₂ (θ x) Q x Q₀) b (0,v)‖≤
      5*(1+4*rowBound C.p C.q)*Real.sqrt (C.a*E) := by
  intro μ g₁ g₂ Q Q₀ E
  rw [show (θ x : B→B)=fun b=>b+correction C.frame hr hr₁ (pairTimes u k) x b from funext (hθ x)]
  cases k with
  | none=>
    have hS : noiseScale 0 0=1 := by norm_num [local_noise_scale,radial]
    simpa only [g₁,g₂,pairG₁,pairG₂,pairTimes,Q,Q₀,hS,mul_one] using
      VisitStackAuxiliaryCubeDirectional.zero C hr hr₁ u x b v
  | some j=>exact VisitStackAuxiliaryCubeDirectional.grid C hr hr₁ j x b v

/-- Actual coefficient motion of the bare physical score on a grid
or zero-gain auxiliary branch. The bound uses exactly the native
local cube/output charge, under the original fixed-centre chart. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Option (Cube C.p)) (timeZero : Times) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let Tm := pairTimes timeZero k
    let β := VisitCoefficientJointHessianPrice.gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 Tm α b)
      (y : ArraySpace (Total C.p C.H+1) d),
    let v := z μ β (normalizedRead β e y)
    let B₀ := Bsrc C x r (pairG₁ C.q k) (pairG₂ C.q C.L k) i.val l j θ
    (∑ k : Option Bool×Fin d,(motion μ β e h B₀ k y)^2) ≤
      bareP C*C.a*(2*s)^2*localCharge C t u i a x y v := by
  intro j l r hr Tm β e h θ hθ y v B₀
  let g₁ := pairG₁ C.q k
  let g₂ := pairG₂ C.q C.L k
  let K := 1+4*rowBound C.p C.q
  let η := s*reduced C.p C.H ζ j
  let α := VisitCoefficientFreshPhysicalCenter.center C.frame x i.val l y
  let b := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let μ₀ := gibbs (scaledPotential C.U C.a)
  let Q := meanForce μ₀ (scaledPotential C.U C.a) (r*noiseScale g₁ g₂)
  let Q₀ := meanForce μ₀ (scaledPotential C.U C.a) r α
  let U₀ := Vsrc C x r g₁ g₂ i.val l j θ
  let V₀ := fderiv ℝ U₀ y (velocity μ β e h y)
  let W₀ := fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,v)
  let H := cube C hr.1 hr.2 (chart C.frame r x i.val l j y) v
  let E := localCharge C t u i a x y v
  have hβ : β^2=p/(1+p) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hb₂ : (1/2:ℝ)≤β^2 := by
    rw [hβ]
    apply (le_div_iff₀ (by linarith : 0<1+p)).mpr
    linarith
  have hvectors := local_vectors (d:=d) C.p1 ζ j ⟨hs.1.le,hs.2⟩ τ.property hb₂
  have hη : |η|≤2*s := (sq_le_sq₀ (abs_nonneg _) (by linarith [hs.1])).mp
    (by rw [sq_abs]; exact hvectors.2.2.2.1)
  have hDisk := pair_disk C k
  have hj := slot_at C i a
  have hQ := cube_le_charge C ht u i a x y v
  have hH : 0≤H := cube_nonneg C hr.1 hr.2 _ _
  have hNon : 0≤E := hH.trans hQ
  have hK : 0≤K := add_nonneg zero_le_one (mul_nonneg (by norm_num) (by unfold rowBound; positivity))
  have hHid : H=tableEnergy μ₀ C.frame hr.1 hr.2 α (WithLp.toLp 2 b) v :=
    (eq_cube C hr.1 hr.2 x i.val l j y v).symm
  have hW₀ : ‖W₀‖≤5*K*Real.sqrt (C.a*H) := by
    rw [hHid]
    exact directional C hr.1 hr.2 k timeZero α b v θ hθ
  have hW : ‖W₀‖≤5*K*Real.sqrt (C.a*E) :=
    hW₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ C.pars.1.le))
      (mul_nonneg (by norm_num) hK))
  have hDV : V₀=η • W₀ := VisitStackAuxiliaryVectorMotion.actual C x hr.1 hr.2 hDisk i.val l j hj
    ζ hs τ.property μ (by linarith) hβ Tm θ hθ y
  have hSmooth := (vector C x hr.1 hr.2 hDisk i.val l j Tm θ hθ).differentiable_one y
  have he (k : Option Bool×Fin d) :
     motion μ β e h B₀ k y=pick k V₀ :=
    VisitStackAuxiliaryBareEuclidean.derivative U₀ y (velocity μ β e h y) hSmooth k
  simp_rw [he]
  have hn : ‖V₀‖≤2*s*(5*K*Real.sqrt (C.a*E)) := by
    rw [hDV,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hη hW (norm_nonneg _) (by linarith [hs.1])
  have h₁ : 3*‖V₀‖^2≤3*(2*s*(5*K*Real.sqrt (C.a*E)))^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by norm_num)
  have hc : (10*K)^2≤bareP C := bare_square C
  have hb : 0≤C.a*(2*s)^2*E := mul_nonneg (mul_nonneg C.pars.1.le (sq_nonneg _)) hNon
  calc
    _ ≤ 3*‖V₀‖^2 := VisitStackAuxiliaryBareEuclidean.price V₀
    _ ≤ _ := h₁
    _ = 75*K^2*(C.a*(2*s)^2*E) := by
      simp only [mul_pow,Real.sq_sqrt (mul_nonneg C.pars.1.le hNon)]
      ring
    _ ≤ (10*K)^2*(C.a*(2*s)^2*E) := by
      apply mul_le_mul_of_nonneg_right _ hb
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num : (75:ℝ)≤10^2) (sq_nonneg K)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc hb).trans_eq (by ring)
end
end ColdStartV13.VisitStackAuxiliaryBareGridPoint
#print axioms ColdStartV13.VisitStackAuxiliaryBareGridPoint.pair_disk
#print axioms ColdStartV13.VisitStackAuxiliaryBareGridPoint.directional
#print axioms ColdStartV13.VisitStackAuxiliaryBareGridPoint.actual
