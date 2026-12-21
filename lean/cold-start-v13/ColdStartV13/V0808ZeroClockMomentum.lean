import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ZeroClockPosition
import ColdStartV13.V0808ClosedNativeReference
import ColdStartV13.VisitReducedArrayGainGeometry

/-! Exact cancellation of every Gaussian tape factor at zero time.
The spare direction reads the same compact normalized old momentum
covector, with its literal physical radius. -/
namespace ColdStartV13.V0808ZeroClockMomentum
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw mid)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ZeroClockPosition (positionRead)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitSparePhysical (basis observedColumn spareGain scaledSpare precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced_enlarged_spare_gain_exact)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def positionBase (P : Measure X) (x : X) := Real.log (stdDensity x)-logDensity P 1 x

theorem relative_log (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hkP : ∀z,0<k z) (b : Fin (n+1)→ℝ) (y : S) :
    Real.log (raw k b y)-logRef P (0,y)=
      positionBase P y.1+mid k (positionRead b y) := by
  have hRef : ref P 1 (0 : ArraySpace (n+1) d →L[ℝ] X) y =
      density P 1 y.1*stdDensity y.2 := by simp [ref]
  simp only [logRef,zero_pow (by decide : (2:ℕ)≠0),sub_zero,zero_smul]
  rw [hRef]
  change Real.log (stdDensity y.1*stdDensity y.2*k (WithLp.toLp 2 (positionRead b y)))-
    Real.log (density P 1 y.1*stdDensity y.2)=
      Real.log (stdDensity y.1)-Real.log (density P 1 y.1)+Real.log (k (WithLp.toLp 2 (positionRead b y)))
  rw [Real.log_mul (mul_pos (stdDensity_pos y.1) (stdDensity_pos y.2)).ne' (hkP _).ne',
    Real.log_mul (stdDensity_pos y.1).ne' (stdDensity_pos y.2).ne',
    Real.log_mul ((gaussian_density_contDiff_pos P zero_lt_one).2 y.1).ne' (stdDensity_pos y.2).ne']
  ring

private theorem read_one (b : Fin (n+1)→ℝ) (j : Fin (n+1)) (u : X) :
    (lift b).adjoint (lift (basis j) u)=b j • u := by
  ext i
  simp only [adjoint_apply_coord]
  have h (k : Fin (n+1)) : (lift (basis j) u) (k,i)=basis j k*u i := lift_apply _ _ _
  simp only [h,basis,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem factor (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    {p : ℝ} (hp : 10≤p) :
    let β := precisionGain p
    let c := ∑i,(η i)^2
    let j := Fin.last n
    let b := observedColumn (spareCompletion η) j β
    (Real.sqrt (β^2-c))⁻¹*b j=β⁻¹ := by
  intro β c j b
  obtain ⟨hβ,hLow,_⟩ := precisionGain_bounds hp
  have hRadius : 0<β^2-c := by
    change 0<(precisionGain p)^2-∑i,(η i)^2
    linarith
  have hMass : 0<1-c := by
    change 0<1-∑i,(η i)^2
    linarith
  have hb : b j=Real.sqrt (β^2-c)/β := by
    unfold b observedColumn scaledSpare
    rw [ite_eq_left rfl,reduced_enlarged_spare_gain_exact η hη β]
    change (Real.sqrt (β^2-c)/Real.sqrt (1-c)*spareCompletion η (Fin.last n))/β=_
    rw [show spareCompletion η (Fin.last n)=Real.sqrt (1-c) by simp [spareCompletion,c],
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hMass).ne']
  rw [hb,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hRadius).ne',one_mul]

theorem direction (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (b : Fin (n+1)→ℝ) (α β : ℝ) (hα : α*b (Fin.last n)=β⁻¹) (y : S) (u : X) :
    dir (fun z=>Real.log (raw k b z)-logRef P (0,z))
      (α • ((0:X),lift (basis (Fin.last n)) u)) y=
      β⁻¹*fderiv ℝ (fun w=>mid k (y.1,w)) (positionRead b y).2 u := by
  let A : S := ((0:X),lift (basis (Fin.last n)) u)
  let T : S→L[ℝ](X×X) := (fst ℝ X (ArraySpace (n+1) d)).prod
    ((lift b).adjoint.comp (snd ℝ X (ArraySpace (n+1) d)))
  let F := fun z : X×X=>mid k z
  have hEq : (fun z=>Real.log (raw k b z)-logRef P (0,z))=
      (fun z=>positionBase P z.1+F (T z)) :=
    funext (relative_log P k hkP b)
  have hP : Differentiable ℝ (positionBase P) :=
    (((ColdStartV13.VisitComplementDensity.stdDensity_contDiff (E:=X)).log
      (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num)).sub
      ((logDensity_contDiff P zero_lt_one 2).differentiable (by norm_num))
  have hF : Differentiable ℝ F :=
    (((hk.log (fun z=>(hkP z).ne')).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff).differentiable (by norm_num))
  have hd := (((hP y.1).hasFDerivAt.comp y (fst ℝ X (ArraySpace (n+1) d)).hasFDerivAt).add
    ((hF (T y)).hasFDerivAt.comp y T.hasFDerivAt)).fderiv
  have hRead : T A=(0,b (Fin.last n) • u) := by
    apply Prod.ext
    · rfl
    · exact read_one b (Fin.last n) u
  have hSpare := ((hF (T y)).hasFDerivAt.comp (T y).2
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) (T y).1 (T y).2)).fderiv
  change fderiv ℝ (fun w=>F ((T y).1,w)) (T y).2=(fderiv ℝ F (T y)).comp (inr ℝ X X) at hSpare
  change fderiv ℝ (fun z : S => positionBase P z.1 + F (T z)) y = _ at hd
  unfold dir
  rw [hEq,hd]
  change fderiv ℝ (positionBase P) y.1 (α • (0:X))+
    fderiv ℝ F (T y) (T (α • A))=
      β⁻¹*fderiv ℝ (fun w=>F ((T y).1,w)) (T y).2 u
  rw [map_smul T, hRead,smul_zero,map_zero,zero_add,hSpare,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  have hpair : α • ((0:X),b (Fin.last n) • u) = ((0:X),α • (b (Fin.last n) • u)) :=
    Prod.ext (smul_zero _) rfl
  rw [hpair,smul_smul,hα]
  have hvec : ((0:X),β⁻¹ • u)=β⁻¹ • ((0:X),u) := Prod.ext (smul_zero _).symm rfl
  rw [hvec,map_smul,smul_eq_mul]

end
end ColdStartV13.V0808ZeroClockMomentum

#assert_standard_axioms ColdStartV13.V0808ZeroClockMomentum.relative_log
#print axioms ColdStartV13.V0808ZeroClockMomentum.relative_log
#assert_standard_axioms ColdStartV13.V0808ZeroClockMomentum.factor
#print axioms ColdStartV13.V0808ZeroClockMomentum.factor
#assert_standard_axioms ColdStartV13.V0808ZeroClockMomentum.direction
#print axioms ColdStartV13.V0808ZeroClockMomentum.direction
