import ColdStartV13.V0903QuantitativeTerminalTelescope
import ColdStartV13.V0903QuantitativeFinalPrices
import ColdStartV13.V0903QuantitativeEdgeCost
import ColdStartV13.V0903QuantitativeLengthOmegaPaid
import ColdStartV13.V0903TimeSurvivalReceiver
import Mathlib.Tactic.Finiteness

/-! Convert the four original on-length bills to signed real integrals,
with *only* the diagonal length bracket spending a coupon on the
physical survival maximum. The rough precision and exponent tails pay
the dyadic endpoint allowance, not a second multiple of that maximum. -/
namespace ColdStartV13.V0903QuantitativeRealFourBill

open MeasureTheory ProbabilityTheory Real
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open VisitLengthDensity (hi law)
open VisitLengthEnds (cutoffConstant tailConstant)
open scoped ENNReal

noncomputable section

def firstFactor (L:ℝ) : ℝ := (V0903QuantitativeLengthOmegaPaid.factor L).toReal

def timeFactor {d:ℕ}(D:Data d) : ℝ :=
  (V0903TimeSurvivalReceiver.factor D.L (4*(D.a*(1/2:ℝ))^2)).toReal

def cost {d:ℕ}(D:Data d)(b g:ℝ) : ℝ :=
  let c := cutoffConstant D.L
  let y := V0903QuantitativeEdgeCost.y
  (c+y)*(firstFactor D.L+(b+8*c*b^2)+2*timeFactor D)+y+g

private theorem cutoff_ge_one {d:ℕ}(D:Data d) : 1≤cutoffConstant D.L := by
  have hL : 1≤(D.L:ℝ) := by exact_mod_cast D.pars.2.2
  have e : 1≤64*(D.L:ℝ) := by linarith only [hL]
  have e' : 1≤(64*(D.L:ℝ))^4 := one_le_pow₀ e
  unfold cutoffConstant
  linarith only [e']

/-- The sampled function arguments carry the very same length law used by
the source production rows. NativeBudgetAmount supplies the finite same-law
values (T,M,I,K); the first and time gains are their exact receiver factors. -/
theorem actual {d:ℕ}(D:Data d)(step:ℕ)(Λ:Measure (Space d×Space d))[IsProbabilityMeasure Λ]
    (A B C Q N:ℝ→ℝ)(J T I K:ℝ≥0∞)(b g G:ℝ)
    (fJ:J≠⊤)(fT:T≠⊤)(fI:I≠⊤)(fK:K≠⊤)(fM:D.maximum step Λ≠⊤)
    (nb:0≤b)(ng:0≤g)(nG:0≤G)
    (m₁:AEStronglyMeasurable (A-B) (law d step))
    (m₂:AEStronglyMeasurable (B-C) (law d step))
    (i₃:Integrable (C-Q) (law d step))
    (m₄:AEStronglyMeasurable (Q-N) (law d step)) :
    let ℓ:=law d step
    let M:=D.maximum step Λ
    let E:=(2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+K.toReal)
    let e:=ENNReal.ofReal E
    let W:=4*((J*ENNReal.ofReal D.a*T)+I)
    let cap:=4*(ENNReal.ofReal (D.q⁻¹^577)*(1+K)+I)
    let Bk:=ENNReal.ofReal (5*D.a*VisitCoefficientPrecisionCeiling.cap D)*K
    let c:=cutoffConstant D.L
    let k:=ENNReal.ofReal c
    let z:=ENNReal.ofReal (tailConstant D.L)
    let a:=V0903QuantitativeLengthOmegaPaid.factor D.L
    let t:=V0903TimeSurvivalReceiver.factor D.L (4*(D.a*(1/2:ℝ))^2)
    (∫⁻s,ENNReal.ofReal |A s-B s| ∂ℓ)≤k*(a*(W+e))+z*((a*(cap+e))*ENNReal.ofReal hi) →
    (∫⁻s,ENNReal.ofReal |B s-C s| ∂ℓ)≤
      ENNReal.ofReal (b+8*c*b^2)*(k*(W+e)+z*((cap+e)*ENNReal.ofReal hi))+
      ENNReal.ofReal ((32*c)⁻¹)*(k*(4*M)+z*(Bk*ENNReal.ofReal hi)+e) →
    ENNReal.ofReal (∫s,C s-Q s ∂ℓ)≤
      2*(k*(t*(W+e))+z*((t*(cap+e))*ENNReal.ofReal hi)) →
    (∫⁻s,ENNReal.ofReal |N s-Q s| ∂ℓ)≤ENNReal.ofReal (g*G) →
    Integrable (A-N) ℓ ∧
      (∫s,A s-N s ∂ℓ)≤M.toReal/8+cost D b g*(4*(D.a*(J.toReal*T.toReal)+I.toReal)+E+G) := by
  intro ℓ M E e W cap Bk c k z a t one two three four
  have nI : 0≤I.toReal := ENNReal.toReal_nonneg
  have nK : 0≤K.toReal := ENNReal.toReal_nonneg
  have nD : 0≤D.a := D.pars.1.le
  have nq : 0<D.q := D.frame.q_pos
  have hc : 1≤c := cutoff_ge_one D
  have c₀ : 0≤c := zero_le_one.trans hc
  have e₀ : 0≤E := by dsimp [E];positivity
  have z₀ : 0≤tailConstant D.L := by unfold tailConstant;positivity
  have hhi : 0≤hi := by norm_num [hi]
  let w:=4*(D.a*(J.toReal*T.toReal)+I.toReal)
  let v:=tailConstant D.L*((4*(D.q⁻¹^577*(1+K.toReal)+I.toReal)+E)*hi)
  let yk:=tailConstant D.L*((5*D.a*VisitCoefficientPrecisionCeiling.cap D*K.toReal)*hi)+E
  have nw:0≤w:=by dsimp [w];positivity
  have fA:a≠⊤:=by dsimp [a,V0903QuantitativeLengthOmegaPaid.factor];finiteness
  have fB:t≠⊤:=by dsimp [t,V0903TimeSurvivalReceiver.factor];finiteness
  have fm:M≠⊤:=fM
  have fW:W≠⊤:=by dsimp only [W];finiteness
  have fcap:cap≠⊤:=by dsimp only [cap];finiteness
  have fBk:Bk≠⊤:=by dsimp only [Bk];finiteness
  have fe:e≠⊤:=ENNReal.ofReal_ne_top
  have fk:k≠⊤:=ENNReal.ofReal_ne_top
  have fz:z≠⊤:=ENNReal.ofReal_ne_top
  have fhi:ENNReal.ofReal hi≠⊤:=ENNReal.ofReal_ne_top
  have wk:W.toReal=w:=by
    dsimp only [W,w]
    rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) fI]
    simp only [ENNReal.toReal_ofNat,ENNReal.toReal_mul,ENNReal.toReal_ofReal nD]
    ring
  have capk:cap.toReal=4*(D.q⁻¹^577*(1+K.toReal)+I.toReal):=by
    dsimp only [cap]
    rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) fI,
      ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) fK]
    simp only [ENNReal.toReal_ofNat,ENNReal.toReal_one,ENNReal.toReal_ofReal (by positivity : 0≤D.q⁻¹^577)]
  have Bkk:Bk.toReal=5*D.a*VisitCoefficientPrecisionCeiling.cap D*K.toReal:=by
    dsimp only [Bk]
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold VisitCoefficientPrecisionCeiling.cap;positivity)]
  have ek:e.toReal=E:=ENNReal.toReal_ofReal e₀
  have kk:k.toReal=c:=ENNReal.toReal_ofReal c₀
  have zk:z.toReal=tailConstant D.L:=ENNReal.toReal_ofReal z₀
  have hik:(ENNReal.ofReal hi).toReal=hi:=ENNReal.toReal_ofReal hhi
  let U:=k*(W+e)+z*((cap+e)*ENNReal.ofReal hi)
  let Y:=k*(4*M)+z*(Bk*ENNReal.ofReal hi)+e
  have fU:U≠⊤:=by dsimp only [U];finiteness
  have fY:Y≠⊤:=by dsimp only [Y];finiteness
  have roU:U.toReal=c*(w+E)+v:=by
    dsimp only [U,v]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_add fW fe,ENNReal.toReal_add fcap fe,wk,capk,ek,kk,zk,hik]
  have roY:Y.toReal=c*(4*M.toReal)+yk:=by
    dsimp only [Y,yk]
    rw [ENNReal.toReal_add (by finiteness) fe,ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul]
    rw [kk,zk,Bkk,hik,ek,ENNReal.toReal_ofNat]
    ring
  have prod (a₀:ℝ≥0∞) :
      k*(a₀*(W+e))+z*((a₀*(cap+e))*ENNReal.ofReal hi)=a₀*U:=by dsimp only [U];ring
  rw [prod] at one three
  change _≤ENNReal.ofReal (b+8*c*b^2)*U+ENNReal.ofReal ((32*c)⁻¹)*Y at two
  let tr:=2*(t*U)
  let dr:=ENNReal.ofReal (b+8*c*b^2)*U+ENNReal.ofReal ((32*c)⁻¹)*Y
  have ftr:tr≠⊤:=by dsimp only [tr];finiteness
  have fdr:dr≠⊤:=by dsimp only [dr];finiteness
  have faU:(a*U)≠⊤:=ENNReal.mul_ne_top fA fU
  have sthree:(∫s,C s-Q s ∂ℓ)≤tr.toReal:=(ENNReal.ofReal_le_iff_le_toReal ftr).mp three
  have ofone:(∫⁻s,ENNReal.ofReal |A s-B s| ∂ℓ)≤ENNReal.ofReal (a*U).toReal:=by
    rwa [ENNReal.ofReal_toReal faU]
  have oftwo:(∫⁻s,ENNReal.ofReal |B s-C s| ∂ℓ)≤ENNReal.ofReal dr.toReal:=by
    rwa [ENNReal.ofReal_toReal fdr]
  have offour:(∫⁻s,ENNReal.ofReal |Q s-N s| ∂ℓ)≤ENNReal.ofReal (g*G):=by
    simpa only [abs_sub_comm] using four
  obtain ⟨inte,raw⟩:=V0903QuantitativeTerminalTelescope.actual ℓ A B C Q N
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (mul_nonneg ng nG)
    m₁ m₂ i₃ m₄ ofone oftwo sthree offour
  have b₀:0≤b+8*c*b^2:=by positivity
  have dis:0≤(32*c)⁻¹:=by positivity
  have dra:dr.toReal=(b+8*c*b^2)*(c*(w+E)+v)+(32*c)⁻¹*(c*(4*M.toReal)+yk):=by
    dsimp only [dr]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal b₀,ENNReal.toReal_ofReal dis,roU,roY]
  have tra:tr.toReal=2*timeFactor D*(c*(w+E)+v):=by
    dsimp only [tr,timeFactor]
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,roU]
    ring
  rw [ENNReal.toReal_mul,dra,tra,roU] at raw
  have edge:=V0903QuantitativeEdgeCost.actual D nI nK
  change 0≤V0903QuantitativeEdgeCost.y ∧ v≤V0903QuantitativeEdgeCost.y*E ∧
    yk≤V0903QuantitativeEdgeCost.y*E at edge
  let Ddrop:=∫s,A s-N s ∂ℓ
  have price:=V0903QuantitativeFinalPrices.consolidate (A:=Ddrop) (N:=0) (Current:=0)
    hc edge.1 e₀ nw nG (show 0≤a.toReal from ENNReal.toReal_nonneg) nb
    (show 0≤timeFactor D from ENNReal.toReal_nonneg) ng edge.2.1 edge.2.2
    (by simpa only [sub_zero,add_assoc] using raw)
  change Ddrop-0-M.toReal/8-cost D b g*(w+E+G)≤0-0 at price
  exact ⟨inte,by linarith only [price]⟩

end
end ColdStartV13.V0903QuantitativeRealFourBill

#assert_standard_axioms ColdStartV13.V0903QuantitativeRealFourBill.actual
#print axioms ColdStartV13.V0903QuantitativeRealFourBill.actual
