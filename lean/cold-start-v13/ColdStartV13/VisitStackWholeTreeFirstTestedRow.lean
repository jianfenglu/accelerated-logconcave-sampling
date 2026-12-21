import ColdStartV13.VisitStackWholeTreeTestedRows
import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackWholeNativeW
import ColdStartV13.VisitStackDiscreteCurvatureUnique

namespace ColdStartV13.VisitStackWholeTreeFirstTestedRow
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath (Program weightsOk)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackNativeFibreChart (KnownFibres native_equiv)
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq restrict_norm_sq)
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH native_first)
open ColdStartV13.VisitStackWholeNativeW (all_rows)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead liftField)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "T" => Tape X n
local notation "S" => State d m

/-- Exact coefficient of the original whole-native first derivative.
Only first-order inputs are imported; the second-order HS graph
need not be attached to the sharp Ω W field. -/
def firstC (q a : ℝ) (n : ℕ) : ℝ :=
  24*(2*(n:ℝ)+1)*(priceC q)^2*a*(2+2*(n:ℝ))^2

/-- Exact single physical output W row, tested at the same raw point
as the original chronological chart. This first-order bill does not
introduce a new frozen inverse or any population/averaging premise. -/
theorem actual {B K s : ℕ} {κ : ℝ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (R : Radii n) (P : Program X n) (hS : smooth 1 P)
    (hReal : Realized (posteriorFrame hB hK hdy hCut hk hSC hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) (hR : unitRadii R) (hw : weightsOk (scaled R P))
    {N : NNReal} (hmix : mixedBlocks N R P) (hcap : (N:ℝ)*(2+2*(n:ℝ))≤1/4)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (C : S≃S) (hC : Differentiable ℝ C) (k : Fin m)
    (hRow : ∀y,readBlock k (C y).2=readBlock k (fitted r hr e y).2) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hSC hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads X n→X→ℝ,DiscreteH F μ R H ∧ (∀ Z z,0≤H Z z) ∧
      ∀ (y : S) (b : Fin m→ℝ) (z : X),
        ‖readBlock k (dArray C y (lift b z)-lift b z)‖^2≤
          firstC q a n*(∑j,(b j)^2)*H (nativeRead R P (y.1,selectArray r y.2)) z := by
  intro q a F μ
  obtain ⟨H,hH,hPrice⟩ := all_rows hB hK hdy hCut hk hU hSC hLip x₀ hmode R P hS hReal hR hw hmix hcap
  obtain ⟨H₀,hH₀,hNonneg,_⟩ := native_first hB hK hdy hCut hk hU hSC hLip x₀ hmode R P hS hReal
  have hEq := discreteH_unique F μ hH₀ hH
  subst H₀
  obtain ⟨c,hX,hObs,hD,_⟩ := native_equiv P hFib
  have hF : fitted r hr e=fullFor r hr c := fitted_eq r hr P e c he hX hObs
  have heC : Differentiable ℝ (fitted r hr e) :=
    ((parallelChart_jets r.pack r.fill (pack_fill r hr) e heD heI).1).differentiable (by norm_num)
  have hFull : Differentiable ℝ (fullFor r hr c) := hF ▸ heC
  refine ⟨H,hH,hNonneg,?_⟩
  intro y b z
  let v := fromRows (fun i=>b (label r i))
  let Z := nativeRead R P (y.1,selectArray r y.2)
  let A := dArray (fitted r hr e) y (lift b z)-lift b z
  have hARow : readBlock k (dArray C y (lift b z)-lift b z)=readBlock k A :=
    row_test C (fitted r hr e) hC heC k hRow y b z
  have hNorm : ‖readBlock k A‖^2≤‖A‖^2 := by
    rw [full_energy]
    exact Finset.single_le_sum (fun i _=>sq_nonneg ‖readBlock i A‖) (Finset.mem_univ k)
  have hA := full_array_displacement r hr c hX (hD.differentiable (by norm_num)) hFull y.1 y.2 z b
  have hObs' : (fun t=>(c (y.1,t)).2)=fun t=>observedArray P (y.1,t) :=
    funext (fun t=>hObs (y.1,t))
  rw [hObs'] at hA
  change dArray (fullFor r hr c) y (lift b z)-lift b z=
    fillArray r (liftField P (colArray v z) (y.1,selectArray r y.2)) at hA
  have eA : A=fillArray r (liftField P (colArray v z) (y.1,selectArray r y.2)) :=
    by
      change dArray (fitted r hr e) y (lift b z)-lift b z=_
      rw [hF]
      exact hA
  have hT := hPrice y.1 (selectArray r y.2) z v
  change ‖flatten (d:=d) (liftField P (colArray v z) (y.1,selectArray r y.2))‖^2≤
    firstC q a n*‖v‖^2*H Z z at hT
  have ha : 0≤a := (Precision.a_pos (A:=B) (K:=K) (by omega)).le
  have h₀ : 0≤firstC q a n := by
    unfold firstC
    exact mul_nonneg (mul_nonneg (by positivity) ha) (sq_nonneg _)
  have hV : ‖v‖^2≤∑j,(b j)^2 := restrict_norm_sq r b
  rw [hARow]
  refine hNorm.trans ?_
  rw [eA,fill_energy r hr]
  exact hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV h₀) (hNonneg Z z))

end
end ColdStartV13.VisitStackWholeTreeFirstTestedRow
#print axioms ColdStartV13.VisitStackWholeTreeFirstTestedRow.actual
