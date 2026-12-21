import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.VisitTerminalThreeMarkBudget
namespace ColdStartV13.VisitTerminalTrueCurvaturePrice
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.VisitTerminalProjectedLaw ColdStartV13.VisitTerminalWeightedRows ColdStartV13.VisitTerminalCalibratedDirect
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCappedBracket
noncomputable section
set_option maxHeartbeats 900000
variable {A S E:Type*}[MeasurableSpace A][MeasurableSpace S][NormedAddCommGroup E][InnerProductSpace ℝ E]
  [MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
local notation "γ" => stdGaussian E
def marked (Y:A→S)(K:S→(E→L[ℝ]E))(Z:A→E)(z:A):=K (Y z) (Z z)
def lower {m:ℕ}(μ:Measure A)(Y:A→S)(T:A→Fin m→E)(X Z F:A→E)(K:S→(E→L[ℝ]E))(η:Fin m→ℝ)(i:Fin m)(h p:ℝ):=
  cost ((μ.prod γ).prod γ) (lo Y T X η i h p) (fun z=>marked Y K (fun x=>Z x+(1+h) • F x) z.1.1)
def upper {m:ℕ}(μ:Measure A)(Y:A→S)(T:A→Fin m→E)(X Z:A→E)(η:Fin m→ℝ)(v:ℝ):=
  cost (μ.prod γ) (hi Y T X η v) (fun z=>Z z.1)
theorem meas (Y:A→S)(mY:Measurable Y)(K:S→(E→L[ℝ]E))(mK:StronglyMeasurable K)
    (Z:A→E)(mZ:Measurable Z):Measurable (marked Y K Z):=by
  have ev:Continuous (fun q:(E→L[ℝ]E)×E=>q.1 q.2):=by fun_prop
  exact ev.measurable.comp ((mK.measurable.comp mY).prodMk mZ)
theorem source_bound {P:Type*}[MeasurableSpace P](μ:Measure A)[IsProbabilityMeasure μ]
    (T:A→P)(mT:Measurable T)(y:P→S)(my:Measurable y)(K:S→(E→L[ℝ]E))(mK:StronglyMeasurable K)
    {a:ℝ}(na:0≤a)(bK:∀y,‖K y‖≤√a)(F:A→E)(mF:Measurable F)(iF:MemLp F 2 μ):
    cost μ T (marked (y ∘ T) K F)≤a*cost μ T F:=by
  have ik:=VisitTerminalThreeMarkBudget.weighted_mem μ _ (my.comp mT) K mK _ bK F mF iF
  have h:=pull μ T F (K ∘ y) (mK.comp_measurable my) (iF.integrable (by norm_num)) (ik.integrable (by norm_num))
  change cost μ T (fun x=>(K ∘ y) (T x) (F x))≤_
  rw [h];unfold cost;rw [←integral_const_mul]
  have iP:=OUProjection.memLp_condExp mT.comap_le iF
  have i₂:MemLp (fun x=>K (y (T x)) (μ[F|MeasurableSpace.comap T inferInstance] x)) 2 μ:=by
    apply iP.of_le_mul (c:=√a)
    · have ev:Continuous (fun q:(E→L[ℝ]E)×E=>q.1 q.2):=by fun_prop
      exact ev.comp_aestronglyMeasurable (((mK.comp_measurable (my.comp mT)).aestronglyMeasurable).prodMk iP.aestronglyMeasurable)
    · filter_upwards with x
      exact ((K (y (T x))).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bK _) (norm_nonneg _))
  apply integral_mono_ae (i₂.integrable_norm_pow (by norm_num : (2:ℕ)≠0)) ((iP.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul a)
  filter_upwards with x
  have H:=((K (y (T x))).le_opNorm (μ[F|MeasurableSpace.comap T inferInstance] x)).trans
    (mul_le_mul_of_nonneg_right (bK _) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (by rw [mul_pow,Real.sq_sqrt na])
/-- Actual shifted true curvature energy. Only the correction mark loses a
factor a. In particular the main donor is the conditional energy of H^(1/2) z
at its unchanged retained position, never the energy of z times a. -/
theorem native [MeasurableSpace.CountablyGenerated S] {m:ℕ}(μ:Measure A)[IsProbabilityMeasure μ]
    (Y:A→S)(mY:Measurable Y)(T:A→Fin m→E)(mT:Measurable T)(X Z F:A→E)(mX:Measurable X)(mZ:Measurable Z)(mF:Measurable F)
    (iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ)(K:S→(E→L[ℝ]E))(mK:StronglyMeasurable K){a:ℝ}(na:0≤a)(bK:∀y,‖K y‖≤√a)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){h L:ℝ}(hL:1≤L)(hh:0<h)(h₁:h≤1/10):
    let G:=fun v=>2*upper μ Y T X (marked Y K Z) η v+3*a*upper μ Y T X F η v
    let R:=2*(∫x,‖marked Y K Z x‖^2 ∂μ)+3*a*(∫x,‖F x‖^2 ∂μ)
    average L (cut h (lower μ Y T X Z F K η i h))≤exp 2*(average L G+(2:ℝ)^(-24*L)*R):=by
  intro G R
  let U:=marked Y K Z
  let V:=marked Y K F
  let W:=fun x=>Z x+(1+h) • F x
  let W':=marked Y K W
  have mU:=meas Y mY K mK Z mZ
  have mV:=meas Y mY K mK F mF
  have mW:Measurable W:=mZ.add (measurable_const.smul mF)
  have mW':=meas Y mY K mK W mW
  have iU:MemLp U 2 μ:=VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK Z mZ iZ
  have iV:MemLp V 2 μ:=VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK F mF iF
  have iW':MemLp W' 2 μ:=VisitTerminalThreeMarkBudget.weighted_mem μ Y mY K mK _ bK W mW (iZ.add (iF.const_smul _))
  have ev:W'=fun x=>U x+(1+h) • V x:=by funext x; simp only [W',W,U,V,marked,map_add,map_smul]
  let u:=upper μ Y T X U η
  let f:=upper μ Y T X F η
  let v:=upper μ Y T X V η
  let q:=lower μ Y T X Z F K η i h
  have mp:=measurable_hi Y mY T mT X mX η
  have ml:=measurable_lo Y mY T mT X mX η i h
  have mq:Measurable q:=VisitTerminalPricedMeasurable.squared ((μ.prod γ).prod γ) _ ml _ ((mW'.comp measurable_fst).comp measurable_fst) (((iW'.comp_fst γ).comp_fst γ).integrable (by norm_num))
  have mpU:Measurable u:=VisitTerminalPricedMeasurable.squared (μ.prod γ) _ mp _ (mU.comp measurable_fst) ((iU.comp_fst γ).integrable (by norm_num))
  have mpF:Measurable f:=VisitTerminalPricedMeasurable.squared (μ.prod γ) _ mp _ (mF.comp measurable_fst) ((iF.comp_fst γ).integrable (by norm_num))
  have mG:Measurable G:=(measurable_const.mul mpU).add (measurable_const.mul mpF)
  have nu(p:ℝ):0≤u p:=integral_nonneg (fun _=>sq_nonneg _)
  have nf(p:ℝ):0≤f p:=integral_nonneg (fun _=>sq_nonneg _)
  have nG(p:ℝ):0≤G p:=add_nonneg (mul_nonneg (by norm_num) (nu p)) (mul_nonneg (by positivity) (nf p))
  have nR:0≤R:=add_nonneg (mul_nonneg (by norm_num) (integral_nonneg (fun _=>sq_nonneg _))) (mul_nonneg (by positivity) (integral_nonneg (fun _=>sq_nonneg _)))
  let S₀:=(2:ℝ)^(-20*L)*R
  have tt:(2:ℝ)^(20*L)*S₀=R:=by dsimp only [S₀];rw [←mul_assoc,←Real.rpow_add (by norm_num:0<(2:ℝ)),show 20*L+-20*L=0 by ring,Real.rpow_zero,one_mul]
  have tt':(2:ℝ)^(-4*L)*S₀=(2:ℝ)^(-24*L)*R:=by dsimp only [S₀];rw [←mul_assoc,←Real.rpow_add (by norm_num:0<(2:ℝ)),show -4*L+-20*L= -24*L by ring]
  rw [←tt']
  apply shifted q G mq mG (fun _=>integral_nonneg (fun _=>sq_nonneg _)) nG hL (show 0≤S₀ by dsimp [S₀];positivity) hh h₁
  · intro s _;rw [tt]
    have ms:Measurable (hi Y T X η s):=mp.comp measurable_prodMk_left
    have c(g:A→E)(ig:MemLp g 2 μ):upper μ Y T X g η s≤∫x,‖g x‖^2 ∂μ:=by
      refine (VisitTerminalPricedMeasurable.contraction (μ.prod γ) _ ms _ (ig.comp_fst γ)).trans_eq ?_
      exact (integral_fun_fst (μ:=μ) (ν:=γ) (fun x=>‖g x‖^2)).trans (by simp)
    exact add_le_add (mul_le_mul_of_nonneg_left (c U iU) (by norm_num)) (mul_le_mul_of_nonneg_left (c F iF) (by positivity))
  · intro p hp hpad
    let s:=p+2
    have ms:Measurable (hi Y T X η s):=mp.comp measurable_prodMk_left
    have a₁:q p≤upper μ Y T X W' η s:=VisitTerminalNativeRows.actual μ Y mY η i hη T mT X mX W' mW' iW' hh.le h₁ hp hpad
    have a₂:upper μ Y T X W' η s≤2*u s+2*(1+h)^2*v s:=by
      rw [ev];exact native_split (μ.prod γ) _ ms _ _ (iU.comp_fst γ) (iV.comp_fst γ) (1+h)
    have a₃:v s≤a*f s:=source_bound (μ.prod γ) (hi Y T X η s) ms (fun q=>q.1.1)
      (measurable_fst.comp measurable_fst) K mK na bK (fun z=>F z.1) (mF.comp measurable_fst) (iF.comp_fst γ)
    have t:2*(1+h)^2≤3:=by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0≤(1/10:ℝ)+h+2 by linarith)]
    change q p≤2*u s+3*a*f s
    refine (a₁.trans a₂).trans (add_le_add_right ?_ _)
    calc
      _ ≤ 2*(1+h)^2*(a*f s):=mul_le_mul_of_nonneg_left a₃ (by positivity)
      _ ≤ 3*(a*f s):=mul_le_mul_of_nonneg_right t (mul_nonneg na (nf s))
      _ = _:=by ring
end
end ColdStartV13.VisitTerminalTrueCurvaturePrice
#print axioms ColdStartV13.VisitTerminalTrueCurvaturePrice.native

