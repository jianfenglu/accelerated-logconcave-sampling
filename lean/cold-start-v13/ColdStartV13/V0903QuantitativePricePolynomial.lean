import ColdStartV13.VisitGeneralMixedNormalize
import ColdStartV13.VisitLengthEnds
import ColdStartV13.V0106BracketTariff
import ColdStartV13.V0903QuantitativeLengthOmegaPaid
import ColdStartV13.V0903TimeSurvivalReceiver

/-! Explicit uniform polynomial for the global projection. Its input is only
L (or the predetermined q⁻³ majorant of L). There is no dependence on the
dimension, history, time index, or the input KL maximum. -/
namespace ColdStartV13.V0903QuantitativePricePolynomial
open Real VisitPrecisionAverage VisitLengthEnds
open scoped ENNReal
noncomputable section
def first (L:ℝ):ℝ := 1+2*(1+endPoint L)^2*(1/2+exp 2)
def time (L t:ℝ):ℝ := (1/2)*((13+3*t)*exp 2+
    2*(1+endPoint L)^2*(1/2+exp 2)+1+60*exp 2)+exp 2
def mixed (B:ℕ)(L:ℝ):ℝ := exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B L (1/8) (1/2))*exp 3)*(exp 2+1))
def ou (L:ℝ):ℝ := V0106BracketTariff.cost*(1+L)^4
def y:ℝ:=601*(5529600*exp 1)+1
def coeff (B:ℕ)(L:ℝ):ℝ :=
  let c:=cutoffConstant L
  let b:=mixed B L
  (c+y)*(first L+(b+8*c*b^2)+2*time L 1)+y+ou L

theorem first_exact (L:ℝ):
    ENNReal.ofReal (first L)=V0903QuantitativeLengthOmegaPaid.factor L :=by
  unfold first V0903QuantitativeLengthOmegaPaid.factor
  rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by norm_num) (exp_pos _).le]

theorem time_exact {L t:ℝ}(ht:0≤t):
    ENNReal.ofReal (time L t)=V0903TimeSurvivalReceiver.factor L t :=by
  unfold time V0903TimeSurvivalReceiver.factor
  rw [ENNReal.ofReal_add (by positivity) (exp_pos _).le,ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_one,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity:0≤2*(1+endPoint L)^2),
    ENNReal.ofReal_add (by norm_num) (exp_pos _).le]

theorem mixed_nn (B:ℕ){L:ℝ}(h:0≤L):0≤mixed B L:=by
  unfold mixed VisitGeneralMixedNormalize.price VisitGeneralMixedNormalize.priceCore
    VisitGeneralSelectedBudget.cap VisitSpectralTailDecay.threshold
  positivity

theorem coeff_nn (B:ℕ){L:ℝ}(h:0≤L):0≤coeff B L:=by
  have hb:=mixed_nn B h
  have hc:=V0106BracketTariff.cost_pos
  unfold coeff first time y ou cutoffConstant endPoint
  positivity

theorem mono (B:ℕ){L r:ℝ}(hL:0≤L)(hlr:L≤r):coeff B L≤coeff B r:=by
  have hr:=hL.trans hlr
  have hc:=V0106BracketTariff.cost_pos
  have gy:0≤y:=by unfold y;positivity
  have bL:=mixed_nn B hL
  have br:=mixed_nn B hr
  have bm:mixed B L≤mixed B r:=by
    dsimp only [mixed, VisitGeneralMixedNormalize.price, VisitGeneralMixedNormalize.priceCore,
      VisitGeneralSelectedBudget.cap, VisitSpectralTailDecay.threshold]
    gcongr
  have cm : cutoffConstant L ≤ cutoffConstant r := by
    unfold cutoffConstant
    gcongr
  have fm : first L ≤ first r := by
    unfold first endPoint
    gcongr
  have tm : time L 1 ≤ time r 1 := by
    unfold time endPoint
    gcongr
  have om : ou L ≤ ou r := by
    unfold ou
    gcongr
  have cl : 0 ≤ cutoffConstant L := by unfold cutoffConstant; positivity
  have cr : 0 ≤ cutoffConstant r := cl.trans cm
  have fl : 0 ≤ first L := by unfold first; positivity
  have tl : 0 ≤ time L 1 := by unfold time; positivity
  change (cutoffConstant L+y)*(first L+(mixed B L+8*cutoffConstant L*(mixed B L)^2)+2*time L 1)+y+ou L ≤
    (cutoffConstant r+y)*(first r+(mixed B r+8*cutoffConstant r*(mixed B r)^2)+2*time r 1)+y+ou r
  gcongr

theorem dominates (B:ℕ){L t:ℝ}(hL:0≤L)(_ht:0≤t)(ht':t≤1):
    let b:=|mixed B L|
    let c:=cutoffConstant L
    (c+y)*(first L+(b+8*c*b^2)+2*time L t)+y+ou L≤coeff B L:=by
  intro b c
  have et:b=mixed B L:=abs_of_nonneg (mixed_nn B hL)
  rw [et]
  dsimp only [coeff]
  have cs:0≤c+y:=by dsimp [c,cutoffConstant,y];positivity
  have tt:time L t≤time L 1:=by unfold time;gcongr
  gcongr

end
end ColdStartV13.V0903QuantitativePricePolynomial
#assert_standard_axioms ColdStartV13.V0903QuantitativePricePolynomial.first_exact
#assert_standard_axioms ColdStartV13.V0903QuantitativePricePolynomial.time_exact
#assert_standard_axioms ColdStartV13.V0903QuantitativePricePolynomial.mono
#assert_standard_axioms ColdStartV13.V0903QuantitativePricePolynomial.dominates
