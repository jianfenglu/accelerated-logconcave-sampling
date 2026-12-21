import ColdStartV13.VisitCoefficientToleranceDyadic
import ColdStartV13.VisitClockMarkPolynomial
import ColdStartV13.VisitFreshSignedPolynomial
import ColdStartV13.VisitCoefficientPhysicalDyadic
import ColdStartV13.VisitCoefficientInitialNativeLag
import ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open Set Real MeasureTheory
namespace ColdStartV13.VisitCoefficientSignedDyadic
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFreshScoreTolerance ColdStartV13.VisitFreshScoreThreshold
open ColdStartV13.VisitCoefficientToleranceDyadic ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitClockMarkPolynomial ColdStartV13.ComparisonTableBounds
noncomputable section
theorem dominated {n:ℕ} {f g:Row→ℝ} (hf:∀z,0≤f z) (h:∀z,f z≤g z) (hg:Poly n g):Poly n f:=by
  obtain ⟨k,hk⟩:=hg;refine ⟨k,fun z hz=>?_⟩
  rw [abs_of_nonneg (hf z)]
  exact (h z).trans ((le_abs_self _).trans (hk z hz))

theorem bills (n:ℕ):Poly n (fun z=>rowBound z.C.p z.C.q) ∧
    Poly n (fun z=>velocityScale z.C.p z.C.q z.C.L) := by
  obtain ⟨_,hq,_,_,_⟩:=basic n
  have h(z:Row):=actual_velocity_prefactors (show 90≤z.C.A by have:=z.C.hA;omega) z.C.k16 rfl z.C.cut
  constructor
  · refine dominated (g:=fun z=>896*(z.C.q⁻¹)^5) ?_ (fun z=>(h z).2.2) ?_
    · intro z;unfold rowBound;positivity
    · exact pmul (pconst n 896) (ppow 5 hq)
  · refine dominated (g:=fun z=>33*(z.C.q⁻¹)^7) ?_ (fun z=>(h z).2.1) ?_
    · intro z;unfold velocityScale;positivity
    · exact pmul (pconst n 33) (ppow 7 hq)

theorem multiplier :
    ∃k:ℕ,∀{d} (C:Data d) (_i:Root C.p) (_b:Prefix C.p C.H),
    VisitFreshSignedPolynomial.poly d C.p C.q C.L*sqrt (2*VisitFreshMomentPrices.price d 4)≤(base C)^k:=by
  let n:=0
  obtain ⟨hd,hq,_,_,_⟩:=basic n
  obtain ⟨hr,hv⟩:=bills n
  have pj:Poly n (fun z=>VisitFreshSignedPolynomial.poly z.d z.C.p z.C.q z.C.L):=by
    dsimp only [VisitFreshSignedPolynomial.poly,VisitFreshMomentPrices.price]
    simp only [div_eq_mul_inv,←inv_pow]
    dyadic_poly
  have ph:Poly n (fun z=>sqrt (2*VisitFreshMomentPrices.price z.d 4)):=by
    refine dominated (g:=fun z=>1+2*VisitFreshMomentPrices.price z.d 4) (fun _=>sqrt_nonneg _) ?_ ?_
    · intro z;have p0:0≤VisitFreshMomentPrices.price z.d 4:=by
                have hm:0≤VisitFreshMomentPrices.moment 4:=integral_nonneg (fun x:ℝ=>pow_nonneg (abs_nonneg _) _)
                unfold VisitFreshMomentPrices.price;positivity
      have hs:=sq_sqrt (show 0≤2*VisitFreshMomentPrices.price z.d 4 by positivity)
      nlinarith only [hs,sq_nonneg (sqrt (2*VisitFreshMomentPrices.price z.d 4)-1)]
    · dsimp only [VisitFreshMomentPrices.price];dyadic_poly
  obtain ⟨k,hk⟩:=pmul pj ph
  refine ⟨k,fun {d} C i b=>?_⟩
  let z:Row:=⟨d,C,i,b,0⟩
  have HH:=hk z (by change |(0:ℝ)|≤(base C)^0;norm_num)
  exact (le_abs_self _).trans HH

end
end ColdStartV13.VisitCoefficientSignedDyadic
#print axioms ColdStartV13.VisitCoefficientSignedDyadic.multiplier

