import ColdStartV13.V0903TimeRemainderYoung
import ColdStartV13.V0903TimeBorelDifferences
import ColdStartV13.V0903TimeJointDomain
import ColdStartV13.VisitTerminalProjectedLaw

namespace ColdStartV13.V0903TimeCurrentBudget
open MeasureTheory Real Set
open V0903TimeScoreCoordinates (Domain mark continuous_mark)
open RelativeDeBruijn (densityLaw logRatio)
open VisitArrayConditioning (Space)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
open VisitTerminalProjectedLaw (cost)
open scoped ENNReal
noncomputable section
variable {Z U V:Type*}[MeasurableSpace Z][NormedAddCommGroup U][NormedSpace ℝ U][FiniteDimensional ℝ U][MeasurableSpace U][BorelSpace U]
    [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V] {d:ℕ}
local notation "X" => Space d
local notation "ip" => inner ℝ

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- Fixed physical time and precision. The three-row error in the sign
equation is charged to the actual two sheared tests, the physical
normal-score defect, and the very same three lower projection costs
that occur in the finite-spare estimate. -/
theorem one (P:Measure Z)[IsProbabilityMeasure P](T:Z→U)(mT:Measurable T)(A:U→L[ℝ]V)
    (ν:Measure U)(τ:Measure V)(F g:U→ℝ)(F' q:V→ℝ)
    (l₀:P.map T=densityLaw ν F)(d₀:Domain («X»:=X) ν F g)
    (l₁:P.map (A ∘ T)=densityLaw τ F')(d₁:Domain («X»:=X) τ F' q)
    (Y N O:X→L[ℝ]U)(Y' O':X→L[ℝ]V)(c:ℝ)(G H K:Z→X)(iG:MemLp G 2 P)(iH:MemLp H 2 P)(iK:MemLp K 2 P):
    let u:=mark (logRatio F g) Y
    let n:=mark (logRatio F g) N
    let w:=mark (logRatio F g) O
    let x:=mark (logRatio F' q) Y'
    let w':=mark (logRatio F' q) O'
    let e:=∫z,ip (u (T z)-x (A (T z))) (P[G|MeasurableSpace.comap T inferInstance] z)+ip (n (T z)-c • x (A (T z))) (P[H|MeasurableSpace.comap T inferInstance] z)+
      ip (w (T z)-w' (A (T z))) (P[K|MeasurableSpace.comap T inferInstance] z) ∂P
    ENNReal.ofReal |e|≤ENNReal.ofReal (1/2)*
      ((∫⁻y,ENNReal.ofReal (‖u y-x (A y)‖^2+‖n y-c • x (A y)‖^2) ∂P.map T)+
      ENNReal.ofReal (∫z,‖w (T z)-w' (A (T z))‖^2 ∂P)+
      ENNReal.ofReal (cost P T G+cost P T H+cost P T K)) := by
  intro u n w x w' e
  have old(L:X→L[ℝ]U):MemLp (mark (logRatio F g) L) 2 (P.map T):=l₀.symm ▸ d₀.2.2.2.1 L
  have new(L:X→L[ℝ]V):MemLp (mark (logRatio F' q) L) 2 (P.map (A ∘ T)):=l₁.symm ▸ d₁.2.2.2.1 L
  have nA(L:X→L[ℝ]V):MemLp (mark (logRatio F' q) L ∘ A) 2 (P.map T):=by
    have e':(P.map T).map A=P.map (A ∘ T):=Measure.map_map A.continuous.measurable mT
    exact (e'.symm ▸ new L).comp_of_map A.continuous.measurable.aemeasurable
  let y:=fun t=>u t-x (A t)
  let b:=fun t=>n t-c • x (A t)
  let o:=fun t=>w t-w' (A t)
  have my:MemLp y 2 (P.map T):=(old Y).sub (nA Y')
  have mb:MemLp b 2 (P.map T):=(old N).sub ((nA Y').const_smul c)
  have mo:MemLp o 2 (P.map T):=(old O).sub (nA O')
  have pz:=V0903TimeRemainderYoung.one P (y ∘ T) (b ∘ T) (o ∘ T) (P[G|MeasurableSpace.comap T inferInstance]) (P[H|MeasurableSpace.comap T inferInstance]) (P[K|MeasurableSpace.comap T inferInstance])
    (my.comp_of_map mT.aemeasurable) (mb.comp_of_map mT.aemeasurable) (mo.comp_of_map mT.aemeasurable)
    (OUProjection.memLp_condExp mT.comap_le iG) (OUProjection.memLp_condExp mT.comap_le iH) (OUProjection.memLp_condExp mT.comap_le iK)
  let f:=fun t=>‖y t‖^2+‖b t‖^2
  have fi:Integrable f (P.map T):=(my.integrable_norm_pow' (p:=2)).add (mb.integrable_norm_pow' (p:=2))
  have nf:∀t,0≤f t:=fun t=>add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ne:0≤∫z,f (T z) ∂P:=integral_nonneg (fun z=>nf _)
  have nz:0≤∫z,‖o (T z)‖^2 ∂P:=integral_nonneg (fun _=>sq_nonneg _)
  have nc:0≤cost P T G+cost P T H+cost P T K:=
    add_nonneg (add_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (integral_nonneg (fun _=>sq_nonneg _))) (integral_nonneg (fun _=>sq_nonneg _))
  have paid:=ENNReal.ofReal_le_ofReal pz
  change ENNReal.ofReal |e|≤ENNReal.ofReal ((1/2:ℝ)*((∫z,f (T z) ∂P)+(∫z,‖o (T z)‖^2 ∂P)+(cost P T G+cost P T H+cost P T K))) at paid
  rw [ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ)),ENNReal.ofReal_add (add_nonneg ne nz) nc,
    ENNReal.ofReal_add ne nz,←integral_map mT.aemeasurable fi.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ nf)] at paid
  exact paid

/-- Physical times and precisions outside the actual windows need no
Borel versions of the projected row coupon. -/
theorem bracket {L:ℝ}(err:ℝ→ℝ)(pos normal row:ℝ→ℝ≥0∞)
    (mp:Measurable (fun p:Ici (10:ℝ)=>pos p.val))(mn:Measurable (fun p:Ici (10:ℝ)=>normal p.val))
    (pt:∀p,10≤p→ENNReal.ofReal |err p|≤ENNReal.ofReal (1/2)*(pos p+normal p+row p))
    (X₀ Y₀ Z₀:ℝ≥0∞)(pBound:(∫⁻p,pos p ∂bracketMeasure L)≤X₀)(nBound:(∫⁻p,normal p ∂bracketMeasure L)≤Y₀)
    (rBound:(∫⁻p,row p ∂bracketMeasure L)≤Z₀):
    (∫⁻p,ENNReal.ofReal |err p| ∂bracketMeasure L)≤ENNReal.ofReal (1/2)*(X₀+Y₀+Z₀) := by
  let P:=bracketMeasure L
  have supp:∀ᵐp ∂P,10≤p:=(V0903TimeJointDomain.precision_support L).mono (fun _ h=>h.1.le)
  let r:=fun t:ℝ=>(⟨max 10 t,le_max_left 10 t⟩:Ici (10:ℝ))
  have mr:Measurable r:=((measurable_const (a:=(10:ℝ))).max (measurable_id (α:=ℝ))).subtype_mk
  have ext (F:ℝ→ℝ≥0∞)(mF:Measurable (fun p:Ici (10:ℝ)=>F p.val)):AEMeasurable F P:=
    (mF.comp mr).aemeasurable.congr (supp.mono (fun t ht=>congrArg F (max_eq_right ht)))
  have pm:=ext pos mp
  have nm:=ext normal mn
  apply (lintegral_mono_ae (supp.mono (fun p hp=>pt p hp))).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' (show AEMeasurable (fun p=>pos p+normal p) P from pm.add nm) row,lintegral_add_left' pm normal]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add pBound nBound) rBound)
end
end ColdStartV13.V0903TimeCurrentBudget
#assert_standard_axioms ColdStartV13.V0903TimeCurrentBudget.one
#assert_standard_axioms ColdStartV13.V0903TimeCurrentBudget.bracket
