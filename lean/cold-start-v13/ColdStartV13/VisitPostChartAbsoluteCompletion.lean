import ColdStartV13.VisitTerminalSharpTree
import ColdStartV13.VisitPostChartTapeRank
import ColdStartV13.VisitPostChartDyadicPrice
import ColdStartV13.VisitPostChartClockRank
import ColdStartV13.VisitPostChartSpatial
import Mathlib.Analysis.Calculus.Gradient.Basic
import ColdStartV13.VisitPostChartPhysicalRaw
import ColdStartV13.VisitPostChartTaggedFourth
import ColdStartV13.VisitPostChartNative
import ColdStartV13.VisitTerminalPhysicalPrice
import ColdStartV13.VisitActualTameRetained
namespace ColdStartV13.VisitPostChartGeometricCost
open ColdStartV13.Precision ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitTerminalCenterBudget
open ColdStartV13.VisitTerminalSharpTree ColdStartV13.VisitTerminalWholePrice ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitPostChartTapeRank
open scoped NNReal
noncomputable section
theorem physical {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hc:A^2≤K) :
    let R:ℝ:=(2:ℝ)^bits A K s
    let n:=M (s*A) (K/2-1)
    let b:ℝ:=D A K hK
    let H:ℝ:=hcap A K hK
    (1+9*((n:ℝ)+1)≤R^20) ∧ (((n:ℝ)+1)*(4*H+24*b)≤R^20) := by
  intro R n b H
  have hK1 : 1≤K := by omega
  have hW : 1≤W K := (show (1:ℝ)≤K by exact_mod_cast hK1).trans (W_dominates hK1)
  have hDy:=congrArg Inv.inv (ε₀_dyadic (A:=A) hK hdy)
  change (ε₀ A K)⁻¹=R⁻¹⁻¹ at hDy
  rw [inv_inv] at hDy
  have hwR:(W K)^A=R := (inv_ε₀ (A:=A) (four_dvd hK hdy)).symm.trans hDy
  have hKR:(K:ℝ)≤R:=(W_dominates hK1).trans ((le_self_pow₀ hW (by omega)).trans_eq hwR)
  have hK512:(512:ℝ)≤K:=by exact_mod_cast (show 512≤K by nlinarith)
  have hR512:=hK512.trans hKR
  have hR0:0≤R:=by linarith
  have hR1:1≤R:=by linarith
  have hK0:(0:ℝ)≤K:=by positivity
  have hb0:0≤b:=(D A K hK).2
  have hb:b≤1:=by
    have Hs:=small hA hK hdy hc
    change b*((K:ℝ)+1)≤1/8 at Hs
    nlinarith only [Hs,mul_nonneg hb0 hK0]
  have hK2:(K:ℝ)+1≤R^2:=by nlinarith only [hKR,hR512,mul_nonneg (sub_nonneg.mpr (show 2≤R by linarith)) hR0]
  have hn : (n:ℝ)≤R:=scheduled hA hK hdy hc
  have hn2:(n:ℝ)+1≤R^2:=by nlinarith only [hn,hR512,mul_nonneg (sub_nonneg.mpr (show 2≤R by linarith)) hR0]
  have he : ((q A K)⁻¹)^(K/4)=R := by simpa only [ε₀,inv_pow] using hDy
  have hir : (ir A K hK:ℝ)=R^8 := by
    change (((q A K)⁻¹)^2)^K=R^8
    rw [←he,←pow_mul,←pow_mul]
    congr 1;have h4:=four_dvd hK hdy;omega
  have hmax: max (lg K) 1=lg K :=by
    apply max_eq_left;change (1:ℝ≥0)≤4*((K:ℝ≥0)+1)
    apply NNReal.coe_le_coe.mp;push_cast;linarith only [show (0:ℝ)≤K by positivity]
  have hH : H=b*(512*b*((K:ℝ)+1)^2*((K:ℝ)+1))+12*b*R^8*(4*((K:ℝ)+1))^2:=by
    change (↑(D A K hK * hs K K (D A K hK) + vcap A K hK * (max (lg K) 1)^2) : ℝ)=_
    rw [hmax];push_cast [lg,hs,vcap];rw [hir]
  have hHs : 512*b*((K:ℝ)+1)^2*((K:ℝ)+1) ≤ R^7 := by
    calc
      _ ≤ R*1*(R^2)^2*R^2:=by gcongr
      _ = _:=by ring
  have hl : 4*((K:ℝ)+1)≤R^3:= (mul_le_mul (by linarith : (4:ℝ)≤R) hK2 (by positivity) hR0).trans_eq (by ring)
  have h2:12*b*R^8*(4*((K:ℝ)+1))^2≤R^15:=by
    calc
      _ ≤ R*1*R^8*(R^3)^2:=by gcongr;linarith
      _ = _:=by ring
  have hH16:H≤R^16:=by
    rw [hH]
    have h7:=mul_le_mul hb hHs (by positivity) zero_le_one
    rw [one_mul] at h7
    calc
      _ ≤ R^15+R^15:=add_le_add (h7.trans (pow_le_pow_right₀ hR1 (by decide))) h2
      _ = 2*R^15:=by ring
      _ ≤ R*R^15:=by gcongr;linarith
      _ = _:=by ring
  have hh0:0≤H:=(hcap A K hK).2
  have hf:4*H+24*b≤R^18:=by
    have h41:4*H≤R^17:=(mul_le_mul (by linarith : (4:ℝ)≤R) hH16 hh0 hR0).trans_eq (by ring)
    have h24:24*b≤R^17:=(mul_le_mul (by linarith : (24:ℝ)≤R) hb hb0 hR0).trans ((mul_one R).le.trans (le_self_pow₀ hR1 (by decide)))
    calc
      _ ≤ R^17+R^17:=add_le_add h41 h24
      _ = 2*R^17:=by ring
      _ ≤ R*R^17:=by gcongr;linarith
      _ = _:=by ring
  constructor
  · have hh9:9*((n:ℝ)+1)≤R^3:=(mul_le_mul (by linarith:(9:ℝ)≤R) hn2 (by positivity) hR0).trans_eq (by ring)
    have hsum:1+9*((n:ℝ)+1)≤(2:ℝ)*R^3:=by linarith only [hh9,one_le_pow₀ hR1 (n:=3)]
    exact hsum.trans (((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)≤R) (pow_nonneg hR0 3)).trans_eq (by ring : R*R^3=R^4)).trans (pow_le_pow_right₀ hR1 (by decide)))
  · exact (mul_le_mul hn2 hf (by positivity) (by positivity)).trans_eq (by ring)
end
end ColdStartV13.VisitPostChartGeometricCost
#print axioms ColdStartV13.VisitPostChartGeometricCost.physical

namespace ColdStartV13.VisitPostChartManuscriptCost
open MeasureTheory ProbabilityTheory Module
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw
open ColdStartV13.VisitPostChartDyadicPrice ColdStartV13.VisitPostChartClockRank
open ColdStartV13.VisitPostChartTapeRank ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.Precision
open scoped ENNReal
noncomputable section
theorem quantitative (T:ℕ) : ∃C:ℕ,∀{A B d:ℕ} {ε κ:ℝ} (_:16*(B+10)≤A) (_:0≤κ) (_:κ≤size d ε^B),
    let s:=depthExponent A (size d ε)
    let K:=2^s
    let L:=bits A K s
    let n:=M (s*A) (K/2-1)
    let ξ₀:=ξ A K κ
    ∀{l h:ℝ},0≤l→l≤((2:ℝ)^L)^T→0≤h→h≤((2:ℝ)^L)^T→
      price (finrank ℝ (Space d)+finrank ℝ (ArraySpace n d)) l h (ENNReal.ofReal (rawCap d n ξ₀))≤ENNReal.ofReal ((2:ℝ)^(L*C)) := by
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (max 256 scalarGaussianFourth) (by norm_num:(1:ℝ)<2)
  let t:=k+T+1
  refine ⟨t*26,?_⟩
  intro A B d ε κ hA hκ hmod s K L n ξ₀ l h hl₀ hl hh₀ hh
  let R:ℝ:=2^L
  have hcut : A^2≤K := (selected_fit A (size d ε)).1
  have hK : 16≤K:=by nlinarith
  have hs:4≤s:=exponent_ge_four hK rfl
  have hL : 1≤L := by
    unfold L bits
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega:K≠0)) (mul_ne_zero (by omega) (by omega)))
  have hR : 2≤R :=by simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hL)
  let r:=R^t
  have ht0:t≠0:=by unfold t;omega
  have hsmall: R≤r:=le_self_pow₀ (by linarith) ht0
  have hkR: (2:ℝ)^k≤r:=(pow_le_pow_left₀ (by norm_num) hR k).trans (pow_le_pow_right₀ (by linarith) (by unfold t;omega))
  have hrank := VisitPostChartTapeRank.scheduled (A:=A) (s:=s) (by omega) hK rfl hcut
  obtain ⟨hd,hξ,hx⟩:=parameters hA hκ hmod
  have hT : R^T≤r:=pow_le_pow_right₀ (by linarith) (by unfold t;omega)
  have hb:=scalar (d:=d) (n:=n) (ξ:=ξ₀)
    (r:=r) ((le_max_left _ _).trans (hk.le.trans hkR)) ((le_max_right _ _).trans (hk.le.trans hkR)) (hrank.trans hsmall)
    (hd.trans hsmall) hξ (hx.trans hsmall) hl₀ (hl.trans hT) hh₀ (hh.trans hT)
  change price _ l h _≤_
  simp only [Space,ArraySpace,finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] 
  exact hb.trans_eq (congrArg ENNReal.ofReal (by dsimp [r,R];rw [←pow_mul,←pow_mul]))
end
end ColdStartV13.VisitPostChartManuscriptCost
#print axioms ColdStartV13.VisitPostChartManuscriptCost.quantitative


namespace ColdStartV13.VisitPostChartSpatialLaw
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp Set
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitArrayConditioning
open scoped ENNReal Gradient
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => X×E

omit [FiniteDimensional ℝ E] in
theorem identity (g:S→ℝ) (hg:Differentiable ℝ g) (hp:∀z,0<g z) (J:X→ℝ) (hJ:Differentiable ℝ J)
    (z:S) (b:X) (c:ℝ) :
    let y:=z.1-b
    let rel := fun x=>Real.log (g (x+b,z.2))+J x+c
    letI : CompleteSpace X := FiniteDimensional.complete ℝ X
    gradient rel y-gradient J y=(toDual ℝ X).symm ((absScore g z).comp (ContinuousLinearMap.inl ℝ X E)) := by
  intro y rel
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L := ContinuousLinearMap.inl ℝ X E
  have hA : HasFDerivAt (fun x:X=>(x+b,z.2)) L y := by
    exact ((hasFDerivAt_id y).add_const b).prodMk (hasFDerivAt_const _ _)
  have he : (y+b,z.2)=z := by simp [y]
  have hlog := ((hg.log (fun u=>(hp u).ne')) (y+b,z.2)).hasFDerivAt.comp y hA
  have hRel := ((hlog.add (hJ y).hasFDerivAt).add_const c).fderiv
  change (toDual ℝ X).symm (fderiv ℝ rel y)-(toDual ℝ X).symm (fderiv ℝ J y)=_
  rw [←map_sub,(show fderiv ℝ rel y=_ from hRel),add_sub_cancel_right,he];rfl

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
theorem real_bound (μ : Measure S) (g:S→ℝ) (hg:ContDiff ℝ 2 g) (hp:∀z,0<g z)
    (J:E→X→ℝ) (hJ:∀e,Differentiable ℝ (J e)) (b:E→X) (c:E→ℝ) {Q:ℝ} (h4:fourth μ g≤ENNReal.ofReal Q) (hQ:0≤Q) :
    let score := fun z:S=>gradient (fun x=>Real.log (g (x+b z.2,z.2))+J z.2 x+c z.2) (z.1-b z.2)-gradient (J z.2) (z.1-b z.2)
    Integrable (fun z=>‖score z‖^4) μ ∧ (∫ z,‖score z‖^4 ∂μ)≤Q := by
  intro score
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L := ContinuousLinearMap.inl ℝ X E
  have hi (z:S):score z=(toDual ℝ X).symm ((absScore g z).comp L) := identity g (hg.differentiable (by norm_num)) hp (J z.2) (hJ z.2) z (b z.2) (c z.2)
  have hD : Continuous (absScore g) := ((hg.log (fun z=>(hp z).ne')).continuous_fderiv (by norm_num))
  have hscale:Continuous (fun z:S=>(absScore g z).comp L) := Continuous.clm_comp hD continuous_const
  have hscore:Continuous score := by rw [funext hi];exact (toDual ℝ X).symm.continuous.comp hscale
  have hE: (∫⁻z,ENNReal.ofReal (‖score z‖^4) ∂μ)≤ENNReal.ofReal Q :=
    (VisitPostChartSpatial.absolute_fourth μ g (hg.differentiable (by norm_num)) hp J hJ b c).trans h4
  have hn : ∀ᵐz ∂μ,0≤‖score z‖^4 := ae_of_all _ (fun _=>by positivity)
  have hI:= (lintegral_ofReal_ne_top_iff_integrable (hscore.norm.pow 4).aestronglyMeasurable hn).1 ((lt_of_le_of_lt hE ENNReal.ofReal_lt_top).ne)
  change Integrable (fun z=>‖score z‖^4) μ at hI
  exact ⟨hI, (ENNReal.ofReal_le_ofReal_iff hQ).1 (by rw [ofReal_integral_eq_lintegral_ofReal hI hn];exact hE)⟩
end
end ColdStartV13.VisitPostChartSpatialLaw
#print axioms ColdStartV13.VisitPostChartSpatialLaw.real_bound

namespace ColdStartV13.VisitPostChartInitialPhase
open MeasureTheory ProbabilityTheory WithLp Set InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartWhitening
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitPostChartActualPhaseFourth ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.VisitRefreshedJointFourth ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
theorem observed {β σ:ℝ} (h:β^2+σ^2=1) : momentumObservedLaw ((stdGaussian X).prod (stdGaussian X)) β σ=(stdGaussian X).prod (stdGaussian X) := by
  let R:=fun z:X×X=>β • z.1+σ • z.2
  have hr:Measurable R := by unfold R;fun_prop
  have hi := normalized_gaussian_sum_law (E:=X) (c:=β) (σ:=σ) (η:=1) one_ne_zero (by simpa only [one_pow] using h)
  have hR:((stdGaussian X).prod (stdGaussian X)).map R=stdGaussian X :=by simpa only [inv_one,one_mul] using hi
  let A := (MeasurableEquiv.prodAssoc : (X×X)×X ≃ᵐ X×(X×X))
  have ha : (((stdGaussian X).prod (stdGaussian X)).prod (stdGaussian X)).map A = (stdGaussian X).prod ((stdGaussian X).prod (stdGaussian X)) := Measure.prodAssoc_prod
  have he : observeMomentum (E:=X) β σ = (Prod.map id R) ∘ A := rfl
  unfold momentumObservedLaw
  rw [he,←Measure.map_map (measurable_id.prodMap hr) A.measurable,ha,←Measure.map_prod_map _ _ measurable_id hr,Measure.map_id,hR]
theorem normScore {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x:E) :
    ‖fderiv ℝ (Real.log ∘ stdDensity) x‖≤‖x‖ := by
  have hp:=stdDensity_pos x
  have hd:=((stdDensity_contDiff (E:=E)).differentiable (by norm_num) x).hasFDerivAt.log hp.ne'
  rw [show fderiv ℝ (Real.log ∘ stdDensity) x=_ from hd.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left (stdDensity_gradient_ratio x) (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)
theorem score (d:ℕ) :
    let f:= stdDensity ∘ (@WithLp.toLp 2 (Space d×Space d))
    fourth ((stdGaussian (Space d)).prod (stdGaussian (Space d))) f ≤ ENNReal.ofReal (64*(d:ℝ)^2*scalarGaussianFourth) := by
  intro f
  let Q: ((Space d)×(Space d))→L[ℝ]Joint (Space d) := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap
  have hQ : ‖Q‖≤2:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) toLp_bound
  have hS : Differentiable ℝ (Real.log ∘ (stdDensity (E:=Joint (Space d)))) :=
    (stdDensity_contDiff.differentiable (by norm_num)).log (fun z=>(stdDensity_pos z).ne')
  have hcov (z:(Space d)×(Space d)): ‖absScore f z‖≤2*‖Q z‖ := by
    change ‖fderiv ℝ ((Real.log ∘ stdDensity) ∘ Q) z‖≤_
    rw [fderiv_comp z (hS _) Q.differentiableAt,Q.fderiv]
    exact ((fderiv ℝ (Real.log ∘ stdDensity) (Q z)).opNorm_comp_le Q).trans ((mul_le_mul (normScore _) hQ Q.opNorm_nonneg (norm_nonneg _)).trans_eq (mul_comm ..))
  unfold fourth
  calc
    _ ≤ ∫⁻ z:(Space d)×(Space d), (16:ℝ≥0∞)*ENNReal.ofReal (‖Q z‖^4) ∂(stdGaussian (Space d)).prod (stdGaussian (Space d)):= by
      apply lintegral_mono;intro z;dsimp only
      have h:=(pow_le_pow_left₀ (absScore f z).opNorm_nonneg (hcov z) 4).trans_eq (by rw [mul_pow];norm_num : (2*‖Q z‖)^4=16*‖Q z‖^4)
      simpa only [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤16),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h
    _ = 16*(∫⁻ y:Joint (Space d),ENNReal.ofReal (‖y‖^4) ∂stdGaussian (Joint (Space d))) := by
      rw [lintegral_const_mul' _ _ (by norm_num),←stdGaussian_product_toL2,lintegral_map (by fun_prop) (WithLp.measurable_toLp 2 ((Space d)×(Space d)))]
      rfl
    _ ≤ _ := by
      refine (mul_le_mul_right (joint_gaussian d) 16).trans_eq ?_
      rw [←ENNReal.ofReal_ofNat 16,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤16)]
      congr 1;ring
end
end ColdStartV13.VisitPostChartInitialPhase
#print axioms ColdStartV13.VisitPostChartInitialPhase.observed
#print axioms ColdStartV13.VisitPostChartInitialPhase.score


namespace ColdStartV13.VisitPostChartEveryStep
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitPostChartFourthTransport
open ColdStartV13.VisitPostChartActualPhaseFourth ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRefreshedJointDensity
open scoped ENNReal
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitPostChartObservedPhase
open ColdStartV13.VisitPostChartWhitening ColdStartV13.VisitPostChartTaggedFourth ColdStartV13.VisitPostChartRawFourth
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitPostChartPhysicalRaw
noncomputable section
set_option maxHeartbeats 1400000
def allRaw {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (p : ℝ) :
    Measure (Space d × ArraySpace ((paddedRows grid H nw g₁ g₂).length+1) d) :=
  let ρ := (phaseLaw F depth ξ history jstep).map (Prod.swap : Space d×Space d → Space d×Space d)
  let n := (paddedRows grid H nw g₁ g₂).length
  let tags := actualMixedTags H time g₁ g₂ paths
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last n
  let a := spareGain e j β
  let Q₁ := lift (d:=d) e
  let G := stdGaussian (Space d)
  (ρ.prod ((baseMeasure d).prod G)).map (fun z : (Space d×Space d)×(Realization d×Space d) =>
    (z.1.2,attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
      (taggedArray tags z.2.1,z.2.2)))
theorem zero {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p:ℝ} (hp:10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length+1

    let μ := allRaw F depth ξ history 0 H nw time g₁ g₂ paths ζ p
    ∃g:State d n→ℝ, μ=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
      fourth μ g≤ENNReal.ofReal (rawCap d n ξ) := by
  intro n μ
  let X:=Space d
  let Y:=ArraySpace n d
  let β:=precisionGain p
  let ν:=phaseLaw F depth ξ history 0
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history 0).1
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβ0 : 0≤β := hb.le
  have hβU : β≤1 := (sq_le_sq₀ hb.le (by norm_num : 0≤(1:ℝ))).1 (by simpa using hβ₁)
  let P:=momentumObservedLaw ν β (Real.sqrt (1-β^2))
  have ho : Measurable (observeMomentum (E:=X) β (Real.sqrt (1-β^2))) := by unfold observeMomentum;fun_prop
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
  let e:=spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ)
  let Q:=lift (d:=d) (observedColumn e (Fin.last _) β)
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X := actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hinit : ν=(stdGaussian X).prod (stdGaussian X) := rfl
  have hσ : β^2+(Real.sqrt (1-β^2))^2=1 := by rw [Real.sq_sqrt (by linarith : 0≤1-β^2)];ring
  have hunit : P=(stdGaussian X).prod (stdGaussian X) :=by dsimp [P];rw [hinit];exact VisitPostChartInitialPhase.observed hσ
  let f := stdDensity ∘ (@WithLp.toLp 2 (X×X))
  have hC : ContDiff ℝ 2 f := stdDensity_contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
  have hpos (z:X×X) : 0<f z := stdDensity_pos _
  have hP : P.map (WithLp.toLp 2)=densityLaw volume (f ∘ (@WithLp.ofLp 2 (X×X))) := by
    rw [hunit,stdGaussian_product_toL2];exact stdGaussian_eq_densityLaw
  have h4 : fourth P f≤ENNReal.ofReal (phaseCap d ξ) := by
    rw [hunit];apply (VisitPostChartInitialPhase.score d).trans
    apply ENNReal.ofReal_le_ofReal
    have hc : 4≤diagCap ξ := by unfold diagCap;have:=div_nonneg (by positivity:(0:ℝ)≤1+ξ) hξ.le;linarith
    have hpow:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤4) hc 4
    have h64 : (64:ℝ)≤(diagCap ξ)^4*4 := by nlinarith
    unfold phaseCap
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (sq_nonneg (d:ℝ))) scalarGaussianFourth_nonneg).trans_eq (by ring)
  let fJ:=f ∘ (@WithLp.ofLp 2 (X×X))
  have hJ : ContDiff ℝ 2 fJ := hC.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff
  have hl := native_likelihood_from_retained ν H nw time hg g₁ g₂ paths hi ζ hζ₀ hζ₁ hp fJ hJ.continuous.measurable hP
  have hU := unit_law P (stdGaussian Y) id measurable_id (show HasLaw (id:Y→Y) (stdGaussian Y) (stdGaussian Y) from ⟨by fun_prop,Measure.map_id⟩) Q hQ fJ hJ hP
  have hsame : μ=(P.prod (stdGaussian Y)).map (fill Q id) := hl.trans hU.symm
  obtain ⟨hD,hS,hpositive,hM⟩ := VisitPostChartRawFourth.mem P (stdGaussian Y) id measurable_id (show HasLaw (id:Y→Y) (stdGaussian Y) (stdGaussian Y) from ⟨by fun_prop,Measure.map_id⟩) Q hQ f hpos hC hP
  rw [hsame]
  refine ⟨_,hD,hS,hpositive,hM.trans ?_⟩
  have hph : 0≤phaseCap d ξ := mul_nonneg (pow_nonneg (cap_pos hξ) _) (mul_nonneg (by positivity) scalarGaussianFourth_nonneg)
  have hz := gaussian n d
  unfold rawCap
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_add hph (mul_nonneg (sq_nonneg _) scalarGaussianFourth_nonneg),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add h4 hz) _

theorem native {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p:ℝ} (hp:10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length+1

    let μ := allRaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    ∃g:State d n→ℝ, μ=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
      fourth μ g≤ENNReal.ofReal (rawCap d n ξ) := by
  cases jstep with
  | zero => exact zero F depth hξ history H nw time hg g₁ g₂ paths hi ζ hζ₀ hζ₁ hp
  | succ j => exact VisitPostChartPhysicalRaw.native F depth hξ history j H nw time hg g₁ g₂ paths hi ζ hζ₀ hζ₁ hp
end
end ColdStartV13.VisitPostChartEveryStep
#print axioms ColdStartV13.VisitPostChartEveryStep.native

namespace ColdStartV13.VisitPostChartStepProbability
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitPostChartFourthTransport
open ColdStartV13.VisitPostChartActualPhaseFourth ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRefreshedJointDensity
open scoped ENNReal
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitPostChartObservedPhase
open ColdStartV13.VisitPostChartWhitening ColdStartV13.VisitPostChartTaggedFourth ColdStartV13.VisitPostChartRawFourth
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitPostChartPhysicalRaw
noncomputable section
set_option maxHeartbeats 1400000

open ColdStartV13.VisitPostChartEveryStep
theorem probability {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d))
    (depth : ℕ) (ξ : ℝ) (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (p : ℝ) :
    IsProbabilityMeasure (allRaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p) := by
  let μ := phaseLaw F depth ξ history jstep
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history jstep).1
  let ρ := μ.map (Prod.swap : Space d×Space d → Space d×Space d)
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let tags := actualMixedTags H time g₁ g₂ paths
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last (paddedRows grid H nw g₁ g₂).length
  let a := spareGain e j β
  let Q := lift (d:=d) e
  let J := lift (d:=d) (basis j)
  let Y := fun z : (Space d×Space d)×(Realization d×Space d) =>
    (z.1.2,attenuateSample Q J a (√(1-a^2)) z.1.1 (taggedArray tags z.2.1,z.2.2))
  have hY : Measurable Y := by
    let n := (paddedRows grid H nw g₁ g₂).length
    let Lr := fun z : (Space d×Space d)×(ArraySpace (n+1) d×Space d) =>
      (z.1.2,attenuateSample Q J a (√(1-a^2)) z.1.1 z.2)
    have hc : Continuous Lr := by unfold Lr attenuateSample replaceProjection; fun_prop
    let K := fun z : (Space d×Space d)×(Realization d×Space d) =>
      (z.1, taggedArray (d:=d) tags z.2.1,z.2.2)
    have hK : Measurable K := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact hc.measurable.comp hK
  exact (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (ρ.prod ((baseMeasure d).prod (stdGaussian (Space d)))))

end
end ColdStartV13.VisitPostChartStepProbability
#print axioms ColdStartV13.VisitPostChartStepProbability.probability

namespace ColdStartV13.VisitPostChartGeneralCertificate
open Set MeasureTheory
open ColdStartV13.VisitStackPriceCalculus
open scoped NNReal
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn

open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw ColdStartV13.VisitPostChartSpatial
open Module InnerProductSpace
open scoped ENNReal Gradient
noncomputable section
set_option maxHeartbeats 1100000
open ColdStartV13.VisitPostChartEveryStep ColdStartV13.VisitPostChartManuscriptCost ColdStartV13.VisitPostChartGeometricCost
theorem produce {d A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hcut:A^2≤K)
    {U:Space d→ℝ} {κ:ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) :
    let depth:=K/2-1
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hcut hk hSC hU hLip x₀ hmode
    let n:=M p depth
    ∀(C:State d n≃State d n),ContDiff ℝ 3 C→ContDiff ℝ 3 C.symm→∀{L H:ℝ},
      0≤L→0≤H→(∀x,‖fderiv ℝ C.symm (C x)‖≤L)→(∀x,‖fderiv ℝ (fderiv ℝ (⇑C)) x‖≤H)→
      ∀{ξ:ℝ},0<ξ→∀(history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1)
        {v:ℝ} (_:10≤v),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ:=reindex hh (allRaw F depth ξ history jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) ζ v)
        let Q:=price (finrank ℝ (Space d)+finrank ℝ (ArraySpace n d)) L H (ENNReal.ofReal (rawCap d n ξ))
        ∃g,μ.map C=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧ fourth (μ.map C) g≤Q ∧
          ∀(J:ArraySpace n d→Space d→ℝ), (∀e,Differentiable ℝ (J e)) → ∀(b:ArraySpace n d→Space d) (c:ArraySpace n d→ℝ),
            let s:=fun z:State d n=>gradient (fun x=>Real.log (g (x+b z.2,z.2))+J z.2 x+c z.2) (z.1-b z.2)-gradient (J z.2) (z.1-b z.2)
            (∫⁻z,ENNReal.ofReal (‖s z‖^4) ∂μ.map C)≤Q := by
  intro depth p F n C hC hI L H hL0 hH0 hL hH ξ hξ hist j tm g₁ g₂ ζ h0 h1 v hv hh μ Q
  let P:=allRaw F depth ξ hist j (depth+1) (size p depth) tm g₁ g₂ (paths p depth) ζ v
  let : IsProbabilityMeasure P:=VisitPostChartStepProbability.probability F depth ξ hist j (depth+1) (size p depth) tm g₁ g₂ (paths p depth) ζ v
  have hp:=VisitPostChartEveryStep.native F depth hξ hist j (depth+1) (size p depth) tm (scheduled_row_inputs hA hK hdy hcut).1 g₁ g₂ (paths p depth) (paths_inj p depth) ζ h0 h1 hv
  have hpc : ∃f,P=densityLaw (vol d ((paddedRows p (depth+1) (size p depth) g₁ g₂).length+1)) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧ fourth P f≤ENNReal.ofReal (rawCap d n ξ) := by
    obtain ⟨f,hm,hD,hpos,hq⟩:=hp
    refine ⟨f,hm,hD,hpos,?_⟩
    exact hq.trans_eq (congrArg (fun k:ℕ=>ENNReal.ofReal (rawCap d k ξ)) hh)
  obtain ⟨g,hm,hReg,hpos,hq⟩:=VisitPostChartNative.reindexed hh P hpc C hC hI hL0 hH0 hL hH
  exact ⟨g,hm,hReg,hpos,hq,fun J hJ b c=>(absolute_fourth (μ.map C) g (hReg.differentiable (by norm_num)) hpos J hJ b c).trans hq⟩
end
end ColdStartV13.VisitPostChartGeneralCertificate
#print axioms ColdStartV13.VisitPostChartGeneralCertificate.produce

