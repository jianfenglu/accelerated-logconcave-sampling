import ColdStartV13.VisitTerminalTrueCurvaturePrice
namespace ColdStartV13.VisitTerminalUpperWindowCosts
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.VisitTerminalProjectedLaw ColdStartV13.VisitTerminalWeightedRows
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.VisitTerminalTrueCurvaturePrice
open ColdStartV13.VisitTerminalNativeRows
noncomputable section
set_option maxHeartbeats 950000
variable {A S E:Type*}[MeasurableSpace A][MeasurableSpace S]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
local notation "γ" => stdGaussian E

/-- Actual upper-window donor: fixed h, and even the padded high precision p.
Prices the true projected mark, true projected position and true curvature mark
through the original B_{p+2}. It does not ask for a numerical sidewise bound,
nor assert pricing at B_p, which cannot hold away from h=1/p. -/
theorem actual {m:ℕ}(μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (T:A→Fin m→E)(mT:Measurable T)(X U Z F:A→E)(mX:Measurable X)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ)(K:S→(E→L[ℝ]E))(mK:StronglyMeasurable K){a:ℝ}(na:0≤a)(bK:∀y,‖K y‖≤√a)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hpad:h*(p+2)≤3/2):
    let Q:=lo Y T X η i h p
    let q:=lower μ Y T X Z F K η i h p
    let s:=p+2
    let u:=upper μ Y T X U η s
    let f:=upper μ Y T X F η s
    let k:=upper μ Y T X (marked Y K Z) η s
    let ν:=(μ.prod γ).prod γ
    cost ν Q (fun z=>F z.1.1)≤f ∧
      cost ν Q (fun z=>U z.1.1)+q≤u+2*k+3*a*f:=by
  intro Q q s u f k ν
  have read(C:A→E)(mC:Measurable C)(iC:MemLp C 2 μ):
      cost ν Q (fun z=>C z.1.1)≤upper μ Y T X C η s:=
    VisitTerminalNativeRows.actual μ Y mY η i hη T mT X mX C mC iC hh hh₁ hp hpad
  let W:=fun x=>Z x+(1+h) • F x
  let M:=marked Y K Z
  let R:=marked Y K F
  let W':=marked Y K W
  have mW:Measurable W:=mZ.add (measurable_const.smul mF)
  have mW':Measurable W':=meas Y mY K mK W mW
  have iM:=VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK Z mZ iZ
  have iR:=VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK F mF iF
  have iW':MemLp W' 2 μ:=VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK W mW (iZ.add (iF.const_smul _))
  have ev:W'=fun x=>M x+(1+h) • R x:=by funext x;simp only [W',W,M,R,marked,map_add,map_smul]
  let r:=upper μ Y T X R η s
  have ms:Measurable (hi Y T X η s):=(measurable_hi Y mY T mT X mX η).comp measurable_prodMk_left
  have a₁:q≤upper μ Y T X W' η s:=read W' mW' iW'
  have a₂:upper μ Y T X W' η s≤2*k+2*(1+h)^2*r:=by
    rw [ev]
    exact native_split (μ.prod γ) _ ms _ _ (iM.comp_fst γ) (iR.comp_fst γ) (1+h)
  have a₃:r≤a*f:=source_bound (μ.prod γ) (hi Y T X η s) ms (fun q=>q.1.1)
    (measurable_fst.comp measurable_fst) K mK na bK (fun z=>F z.1) (mF.comp measurable_fst) (iF.comp_fst γ)
  have nf:0≤f:=integral_nonneg (fun _=>sq_nonneg _)
  have t:2*(1+h)^2≤3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hh₁) (show 0≤(1/10:ℝ)+h+2 by linarith)]
  have aq:q≤2*k+3*a*f:=(a₁.trans a₂).trans (add_le_add_right (calc
    _ ≤ 2*(1+h)^2*(a*f):=mul_le_mul_of_nonneg_left a₃ (by positivity)
    _ ≤ 3*(a*f):=mul_le_mul_of_nonneg_right t (mul_nonneg na nf)
    _ = _:=by ring) _)
  exact ⟨read F mF iF,(add_le_add (read U mU iU) aq).trans_eq (by ring)⟩
end
end ColdStartV13.VisitTerminalUpperWindowCosts
#print axioms ColdStartV13.VisitTerminalUpperWindowCosts.actual
