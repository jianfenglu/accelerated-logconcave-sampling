import ColdStartV13.ClockJoinedFlow
import ColdStartV13.ClockActualColumn
import ColdStartV13.ClockActualGaussianCoefficient
import ColdStartV13.ClockScalarEnergyBridge
import ColdStartV13.GainActualClockAll
import ColdStartV13.GainAngleFlow

/-! True physical clock and its tested Gaussian generator data, on the
same deterministic axis and skew orbit. -/
namespace ColdStartV13.ClockActualGeneratorData
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainForwardClock ColdStartV13.GainAngleFlow
open ColdStartV13.GainActualForwardClock ColdStartV13.GainActualClockAll ColdStartV13.GainClockSecond
open ColdStartV13.ClockJoinedFlow ColdStartV13.ClockJoinedGaussian ColdStartV13.ClockActualColumn
open ColdStartV13.ClockActualGaussianCoefficient ColdStartV13.ClockPureSobolev
open ColdStartV13.ClockPureSkew ColdStartV13.ClockScalarEnergyBridge
open ColdStartV13.ClockGaussianSupport ColdStartV13.ClockSkewCoefficient
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAxisInverseMatrix ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockDivergenceSobolev ColdStartV13.ClockProductRows
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)

set_option maxHeartbeats 2100000 in
theorem actual_clock_generator_data {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8) (x : W) (δ : ℝ) (hδ : 0<δ) (L : ℕ) (hL : 0<L) :
    let R := Real.sqrt (1-s^2)
    let ρ := R/2
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian W).prod (stdGaussian W)
    let G := Real.exp (a*r^2*s)
    let K := |δ/ρ^2| * (G*(16*a*r*s))
    let N := 2*L-1
    let D := 4*(16*(N:ℝ))*((N:ℝ)+1)*(1+G*(16*a*r^2*s))
    ∃ A : W×W→ℝ→W, ∃ φ : W≃W, (∀ w,φ w=A (x,w) s) ∧
      (∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      let M := fun w=> -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A (y,w) s) x))
      let Q := fun t w=>axisForce μ F r x t (A (x,w) t)
      let V := skewVelocity δ M (fun w=>meanForce μ F r x-Q s w)
      ∃ Ψ : ℝ→(W×W)→(W×W),
        (∀ p,Ψ 0 p=p) ∧
        (∀ u∈Icc 0 1,∀ p,HasDerivAt (fun v=>Ψ v p) (V (Ψ u p)) u) ∧
        (∀ u∈Icc 0 1,Measure.map (Ψ u) Γ=Γ) ∧
        let C : Mat (ι⊕ι) := fun i j z=>(δ/ρ^2)*liftSkew (ofOp M) i j z
        (∀ i j,smoothGrowth ρ (C i j)) ∧
        (∀ z i j,C i j z= -C j i z) ∧
        (∀ z i,joined V z i=ρ^2*divergence (C i) z) ∧
        ∀ j≤2*L-1,∀ z,Both (jetMatrix ρ z C j) (K*D^j) := by
  intro R ρ F μ Γ G K N D
  have hRs : 0<1-s^2 := by
    nlinarith [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hR : 0<R := Real.sqrt_pos.mpr hRs
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hN : 0<N := by dsimp [N]; omega
  obtain ⟨A,φ,hφ,hA,Ψ,hΨ0,hΨ,hΨm,_,hQC⟩ := v13_actual_clock_all_jets L hk ha hr hr1 hU hsc
    hLip x₀ hmode hs hs1 x δ hδ
  let M := fun w=> -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A (y,w) s) x))
  let Q := fun t w=>axisForce μ F r x t (A (x,w) t)
  let V := skewVelocity δ M (fun w=>meanForce μ F r x-Q s w)
  let C := fun i j z=>(δ/ρ^2)*liftSkew (ofOp M) i j z
  let aN : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry (meanForce μ F))
      (Ioi (0:ℝ) ×ˢ (univ : Set W)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (d : ℝ) (hd : 0<d) (hdr : d≤r) : LipschitzWith aN (meanForce μ F d) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode d hd (hdr.trans hr1)
  obtain ⟨e,b,he,hb,P,_,hP₀,_,_,hPt⟩ := smooth_even_angle_flow hr hs hs1 (meanForce μ F) hf aN hK
  let P₀ := fun (p : W×W) (v : ℝ)=>P v 0 p.1 p.2
  have hP (p : W×W) : P₀ p 0=p.2 ∧ ∀ v∈Icc 0 s, HasDerivWithinAt (P₀ p)
      (-r • axisForce μ F r p.1 v (P₀ p v)) (Icc 0 s) v := by
    refine ⟨hP₀ 0 p.1 p.2,fun v hv=>?_⟩
    have H := hPt v ⟨by linarith [hv.1,hs.trans hb],hv.2.trans_lt hb⟩ 0
      (show |(0:ℝ)|≤e by simpa using he.le) p.1 p.2
    simpa [P₀,axisForce] using H.hasDerivWithinAt (s:=Icc 0 s)
  have hsS : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  have hEq (y w : W) : P s 0 y w=A (y,w) s :=
    axis_paths_agree P₀ A (meanForce μ F) hr hs hs1 aN hK hP hA (y,w) s hsS
  have hφP (w : W) : φ w=P s 0 x w := (hφ w).trans (hEq x w).symm
  have hfun (w : W) : (fun y=>P s 0 y w)=(fun y=>A (y,w) s) := funext (fun y=>hEq y w)
  have hCoeff (n : ℕ) (hn : 0<n) :=
    actual_gaussian_clock_symbol_caps (δ:=δ) hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb he hSmall
      P hP₀ hPt x φ hφP n hn
  have hCstat (n : ℕ) (hn : 0<n) :
      Smooth C ∧ (∀ i j z,C i j z= -C j i z) ∧
      ∀ z j,j≤n → Both (jetMatrix ρ z C j)
        (K*(4*(16*(n:ℝ))*((n:ℝ)+1)*(1+G*(16*a*r^2*s)))^j) := by
    have H := hCoeff n hn
    dsimp only at H
    simp_rw [hfun] at H
    refine ⟨H.1,H.2.1,fun z j hj=>?_⟩
    have H' := H.2.2 z j hj
    convert H' using 1
    dsimp [K,G,ρ,R]
    ring
  have hCG := clock_coeff_growth ρ C (hCstat N hN).1 (fun j=> by
    let n := max 1 j
    have hn : 0<n := by dsimp [n]; omega
    let c := K*(4*(16*(n:ℝ))*((n:ℝ)+1)*(1+G*(16*a*r^2*s)))^j
    refine ⟨c,by dsimp [c,G]; positivity,fun z=>?_⟩
    exact (hCstat n hn).2.2 z j (le_max_right 1 j))
  have hM : Smooth (ofOp M) := by
    intro i j
    let E := fun w : W=>joinL (w,0)
    have hE : ContDiff ℝ ∞ E := (joinL (ι:=ι)).contDiff.comp (contDiff_id.prodMk contDiff_const)
    have hEc (w : W) : projectLeft (E w)=w := PiLp.ext fun _=>rfl
    have hM' (w : W) : ofOp M i j w=(δ/ρ^2)⁻¹*C (.inl i) (.inr j) (E w) := by
      change _=(δ/ρ^2)⁻¹*((δ/ρ^2)*ofOp M i j (projectLeft (E w)))
      rw [hEc,← mul_assoc,inv_mul_cancel₀ (by positivity : δ/ρ^2≠0),one_mul]
    rw [funext hM']
    exact contDiff_const.mul (((hCstat N hN).1 (.inl i) (.inr j)).comp hE)
  have hS := actual_column_divergence hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x A φ hφ hA
    ((hQC s hsS).1.continuous) (fun i j=>(hM i j).of_le (by simp))
  have hB (w : W) (j : ι) : (meanForce μ F r x-Q s w) j= -GainClockSecondEnergy.skewColDivergence (ofOp M) j w := by
    rw [← hS w j]
    simp only [← PiLp.neg_apply,neg_sub]
    rfl
  have hCdiv : ∀ z i,joined V z i=ρ^2*divergence (C i) z :=
    fun z i=>joined_skew_operator hρ.ne' M _ hM hB z i
  exact ⟨A,φ,hφ,hA,Ψ,hΨ0,hΨ,hΨm,hCG,
    fun z i j=>(hCstat N hN).2.1 i j z,hCdiv,fun j hj z=>(hCstat N hN).2.2 z j hj⟩

end
end ColdStartV13.ClockActualGeneratorData
#print axioms ColdStartV13.ClockActualGeneratorData.actual_clock_generator_data
