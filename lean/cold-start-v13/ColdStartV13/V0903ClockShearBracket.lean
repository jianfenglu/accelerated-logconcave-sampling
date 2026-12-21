import ColdStartV13.V0903ClockRemainderBracket
import ColdStartV13.VisitTerminalActualPrecisionPrice

/-! Pay the sheared position and the discarded KL together with one
translated upper coupon, using the larger of two genuine Borel
old-mark projections. No precision-indexed choice of smooth upper
densities, and no measurability of its Fisher proxy, is required. -/
namespace ColdStartV13.V0903ClockShearBracket
open Set MeasureTheory ProbabilityTheory Real
open VisitTerminalProjectedLaw (cost)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section

theorem shift {L S t:ℝ}(hL:1≤L)(hS:0≤S)(ht:0≤t)
    (u v:ℝ→ℝ)(mu:Measurable u)(mv:Measurable v)(nu:∀p,0≤u p)
    (Ω G D:ℝ→ℝ≥0∞)
    (upper:∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (u p)≤Ω p ∧ ENNReal.ofReal (v p)≤Ω p)
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S))
    (shear:∀p∈Ioc 10 (endPoint L),G p≤2*ENNReal.ofReal (u (p+2))+ENNReal.ofReal t*D p)
    (drop:∀p∈Ioc 10 (endPoint L),D p≤ENNReal.ofReal (v (p+2))):
    (∫⁻p,G p ∂bracketMeasure L)≤ENNReal.ofReal ((2+t)*exp 2)*
      ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S)):=by
  let f:=fun p=>max (u p) (v p)
  let K:=(2+t)/60
  have hK:0≤K:=by dsimp only [K];positivity
  have nf(p:ℝ):0≤f p:=(nu p).trans (le_max_left _ _)
  have m:Measurable f:=mu.max mv
  have point(p:ℝ)(hp:p∈Icc 10 (endPoint L+2)):ENNReal.ofReal (f p)≤Ω p:=by
    rcases le_total (u p) (v p) with h|h
    · simpa only [f,max_eq_right h] using (upper p hp).2
    · simpa only [f,max_eq_left h] using (upper p hp).1
  let H:=fun p=>ENNReal.ofReal (60*f (p+2))
  have paid:=V0903ClockRemainderBracket.dominated L hL hS f m nf Ω point cap H (fun _ _=>le_rfl)
  have support:∀ᵐ p ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have e(p:ℝ)(hp:p∈Ioc 10 (endPoint L)):G p≤ENNReal.ofReal K*H p:=by
    have loss:=drop p hp
    apply (shear p hp).trans
    have e₁:ENNReal.ofReal (u (p+2))≤ENNReal.ofReal (f (p+2)):=ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have e₂:D p≤ENNReal.ofReal (f (p+2)):=loss.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    apply (add_le_add (mul_le_mul_right e₁ 2) (mul_le_mul_right e₂ (ENNReal.ofReal t))).trans_eq
    change 2*ENNReal.ofReal (f (p+2))+ENNReal.ofReal t*ENNReal.ofReal (f (p+2))=
      ENNReal.ofReal K*ENNReal.ofReal (60*f (p+2))
    rw [←add_mul,←ENNReal.ofReal_mul hK,←ENNReal.ofReal_ofNat (n:=2),
      ←ENNReal.ofReal_add (by norm_num) ht,←ENNReal.ofReal_mul (by linarith only [ht])]
    congr 1
    dsimp only [K]
    ring
  calc
    _ ≤ ∫⁻p,ENNReal.ofReal K*H p ∂bracketMeasure L:=lintegral_mono_ae (support.mono (fun p hp=>e p hp))
    _ = ENNReal.ofReal K*(∫⁻p,H p ∂bracketMeasure L):=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _:=by
      apply (mul_le_mul_right paid (ENNReal.ofReal K)).trans_eq
      rw [←mul_assoc,←ENNReal.ofReal_mul hK]
      congr 2
      dsimp only [K]
      ring

/-- For the native old position U and transverse momentum mark M at
a fixed physical time, both upper old versions are Borel on the same
precision-indexed observation. Plug the pointwise lower score and
the fibre LSI into the same max rather than charging Ω twice. -/
theorem observed {A B H:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace.CountablyGenerated B]
    [NormedAddCommGroup H][InnerProductSpace ℝ H][MeasurableSpace H][BorelSpace H][FiniteDimensional ℝ H]
    (P:Measure A)[IsProbabilityMeasure P](T:ℝ→A→B)(mT:Measurable (fun z:ℝ×A=>T z.1 z.2))
    (U M:A→H)(mU:Measurable U)(mM:Measurable M)(iU:Integrable U P)(iM:Integrable M P)
    {L S t:ℝ}(hL:1≤L)(hS:0≤S)(ht:0≤t)(Ω G D:ℝ→ℝ≥0∞)
    (upper:∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (cost P (T p) U)≤Ω p ∧
      ENNReal.ofReal (1/2)*ENNReal.ofReal (cost P (T p) M)≤Ω p)
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S))
    (shear:∀p∈Ioc 10 (endPoint L),G p≤2*ENNReal.ofReal (cost P (T (p+2)) U)+ENNReal.ofReal t*D p)
    (drop:∀p∈Ioc 10 (endPoint L),D p≤ENNReal.ofReal (1/2)*ENNReal.ofReal (cost P (T (p+2)) M)):
    (∫⁻p,G p ∂bracketMeasure L)≤ENNReal.ofReal ((2+t)*exp 2)*
      ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S)):=by
  let u:=fun p=>cost P (T p) U
  let v:=fun p=>(1/2:ℝ)*cost P (T p) M
  have mu:=VisitTerminalPricedMeasurable.squared P _ mT U mU iU
  have mv:=VisitTerminalPricedMeasurable.squared P _ mT M mM iM
  have n(p:ℝ)(f:A→H):0≤cost P (T p) f:=integral_nonneg (fun _=>sq_nonneg _)
  have ve(p:ℝ):ENNReal.ofReal (v p)=ENNReal.ofReal (1/2)*ENNReal.ofReal (cost P (T p) M):=
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)
  exact shift hL hS ht u v mu (measurable_const.mul mv) (fun p=>n p U)
    Ω G D
    (fun p hp=>by rw [ve];exact upper p hp) cap shear (fun p hp=>by rw [ve];exact drop p hp)
/-- Jointly price the Y and N rows of the signed time remainder using
the same larger upper coupon. Arguments u and v are, respectively,
the original upper position cost and *half* the upper skew cost, so
each is dominated by one and the same native array bill. -/
theorem differences {L S t:ℝ}(hL:1≤L)(hS:0≤S)(ht:0≤t)
    (u v:ℝ→ℝ)(mu:Measurable u)(mv:Measurable v)(nu:∀p,0≤u p)
    (Ω D G:ℝ→ℝ≥0∞)
    (upper:∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (u p)≤Ω p ∧ ENNReal.ofReal (v p)≤Ω p)
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S))
    (drop:∀p∈Ioc 10 (endPoint L),D p≤ENNReal.ofReal (v (p+2)))
    (pair:∀p∈Ioc 10 (endPoint L),G p≤3*ENNReal.ofReal (u (p+2))+
      3*(2*ENNReal.ofReal (u (p+2))+ENNReal.ofReal t*D p)+4*ENNReal.ofReal (v (p+2))):
    (∫⁻p,G p ∂bracketMeasure L)≤ENNReal.ofReal ((13+3*t)*exp 2)*
      ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S)):=by
  let f:=fun p=>max (u p) (v p)
  let a:=fun p=>ENNReal.ofReal (f (p+2))
  have u'(p:ℝ):ENNReal.ofReal (u (p+2))≤a p:=ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have v'(p:ℝ):ENNReal.ofReal (v (p+2))≤a p:=ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have f'(p:ℝ)(hp:p∈Icc 10 (endPoint L+2)):ENNReal.ofReal (f p)≤Ω p:=by
    by_cases h:u p≤v p
    · simpa only [f,max_eq_right h] using (upper p hp).2
    · simpa only [f,max_eq_left (le_of_not_ge h)] using (upper p hp).1
  have b:∀p∈Ioc 10 (endPoint L),G p≤2*ENNReal.ofReal (f (p+2))+ENNReal.ofReal (11+3*t)*a p:=by
    intro p hp
    have de:(D p)≤a p:=(drop p hp).trans (v' p)
    apply (pair p hp).trans
    calc
      _ ≤ 3*a p+3*(2*a p+ENNReal.ofReal t*a p)+4*a p:=by gcongr <;> first | exact u' p | exact de | exact v' p
      _ = _:=by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        change 3*a p+3*(2*a p+ENNReal.ofReal t*a p)+4*a p=2*a p+(11+3*ENNReal.ofReal t)*a p
        ring
  have h:=shift hL hS (show 0≤11+3*t by positivity) f f (mu.max mv) (mu.max mv)
    (fun p=>(nu p).trans (le_max_left _ _)) Ω G a (fun p hp=>⟨f' p hp,f' p hp⟩) cap b (fun _ _=>le_rfl)
  simpa only [show (2:ℝ)+(11+3*t)=13+3*t by ring] using h

/-- Price the actual nonnegative lower KL drop at p by the half-skew
coupon at p+2. Scaling the already verified shifted estimate and
cancelling the fixed factor 60 retains the original e² constant. -/
theorem loss {L S:ℝ}(hL:1≤L)(hS:0≤S)
    (f:ℝ→ℝ)(mf:Measurable f)(nf:∀p,0≤f p)(Ω G:ℝ→ℝ≥0∞)
    (upper:∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (f p)≤Ω p)
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S))
    (drop:∀p∈Ioc 10 (endPoint L),G p≤ENNReal.ofReal (f (p+2))):
    (∫⁻p,G p ∂bracketMeasure L)≤ENNReal.ofReal (exp 2)*
      ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S)):=by
  let a:=ENNReal.ofReal 60
  have a₀:a≠0:=(ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<60)).ne'
  have aF:a≠⊤:=ENNReal.ofReal_ne_top
  have h:=V0903ClockRemainderBracket.dominated L hL hS f mf nf Ω upper cap (fun p=>a*G p)
    (fun p hp=>by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤60)]
      exact mul_le_mul_right (drop p hp) a)
  rw [lintegral_const_mul' _ _ aF,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤60),mul_assoc] at h
  change a*(∫⁻p,G p ∂bracketMeasure L)≤a*(ENNReal.ofReal (exp 2)*
    ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S))) at h
  have e:=mul_le_mul_right h a⁻¹
  simpa only [ENNReal.inv_mul_cancel_left a₀ aF] using e

/-- A finite common pointwise envelope for the two physical score tests.
Only the true two upper coupons at the shifted precision are used. -/
theorem uniform {t K:ℝ}(ht:0≤t) {u v d Z G:ℝ≥0∞}
    (hu:u≤ENNReal.ofReal K)(hv:v≤ENNReal.ofReal K)(hd:d≤v)
    (hz:Z≤2*u+ENNReal.ofReal t*d)
    (hg:G≤3*u+3*(2*u+ENNReal.ofReal t*d)+4*v):
    Z≤ENNReal.ofReal ((13+3*t)*K) ∧ G≤ENNReal.ofReal ((13+3*t)*K):=by
  let B:=ENNReal.ofReal K
  let a:=ENNReal.ofReal t
  have h:(13+3*a)*B=ENNReal.ofReal ((13+3*t)*K):=by
    rw [ENNReal.ofReal_mul (by positivity : 0≤13+3*t),
        ENNReal.ofReal_add (by norm_num : (0:ℝ)≤13) (by positivity : 0≤3*t),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    simp only [B,a,ENNReal.ofReal_ofNat]
  have b:2*u+a*d≤2*B+a*B:=
    add_le_add (mul_le_mul_right hu 2) (mul_le_mul_right (hd.trans hv) a)
  have s:2+a≤13+3*a:=
    add_le_add (by norm_num) (le_mul_of_one_le_left' (by norm_num))
  constructor
  · refine hz.trans (b.trans ?_)
    rw [←h,←add_mul]
    exact mul_le_mul_left s B
  · refine hg.trans ?_
    rw [←h]
    calc
      _ ≤ 3*B+3*(2*B+a*B)+4*B:=
        add_le_add (add_le_add (mul_le_mul_right hu 3) (mul_le_mul_right b 3)) (mul_le_mul_right hv 4)
      _ = _ := by ring

end
end ColdStartV13.V0903ClockShearBracket
#assert_standard_axioms ColdStartV13.V0903ClockShearBracket.shift
#assert_standard_axioms ColdStartV13.V0903ClockShearBracket.observed

#assert_standard_axioms ColdStartV13.V0903ClockShearBracket.differences

#assert_standard_axioms ColdStartV13.V0903ClockShearBracket.loss

#assert_standard_axioms ColdStartV13.V0903ClockShearBracket.uniform
