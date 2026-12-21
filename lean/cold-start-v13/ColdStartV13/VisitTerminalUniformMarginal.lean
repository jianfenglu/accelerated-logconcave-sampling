import ColdStartV13.VisitTerminalSameLawMarkQuotient
namespace ColdStartV13.VisitTerminalUniformMarginal
open Set Real Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalFiniteMarginalJets ColdStartV13.VisitGaussianProjectionMoments
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {X V E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
 [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

omit [CompleteSpace E] [NormedSpace ℝ X] in
/-- Uniform moment cost at fixed gain across an actual compact interval. The
gain is retained as a parameter, not differentiated or integrated here. The
true normalizer is used before dividing, and the proof uses only a common
two-sided envelope, not assumed uniform conditional moments. -/
theorem compactRatio (p:ℝ→X→V→ℝ)(A:ℝ→X→V→E) {l u C L c b D:ℝ}
    (hlu:l≤u)(hC:0<C)(hL:0<L)(hc:0<c)(hb:0≤b)(hD:0≤D)(n:ℕ)
    (hp:∀s∈Icc l u,∀x,Integrable (p s x) volume)
    (hpos:∀s∈Icc l u,∀x v,0≤p s x v)
    (hUp:∀s∈Icc l u,∀x v,p s x v≤C*exp (-c*‖v‖^2))
    (hLo:∀s∈Icc l u,∀x,L*exp (-b*‖x‖^2)≤∫v,p s x v)
    (hM:∀s∈Icc l u,∀x,AEStronglyMeasurable (A s x) volume)
    (hA:∀s∈Icc l u,∀x v,‖A s x v‖≤D*(1+‖x‖+‖v‖)^n*p s x v):
    ∃K≥0,∀s∈Icc l u,∀x,‖∫v,A s x v‖≤K*(1+‖x‖)^n*(∫v,p s x v):=by
  let clip:=fun s:ℝ=>max l (min u s)
  have hcI(s:ℝ):clip s∈Icc l u:=⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩
  have hcs(s:ℝ)(hs:s∈Icc l u):clip s=s:=by
    dsimp [clip];rw [min_eq_right hs.2,max_eq_right hs.1]
  let f:=fun z:ℝ×X=>p (clip z.1) z.2
  let g:=fun z:ℝ×X=>A (clip z.1) z.2
  have hr : ∃K≥0,∀z:ℝ×X,‖∫v,g z v‖≤K*(1+‖z‖)^n*(∫v,f z v):=by
    apply ratio volume f g n hC hL hc hb hD
    · exact PosteriorEntropyEnvelope.gaussian_volume_integrable (by positivity)
    · exact fun z=>hp _ (hcI _) z.2
    · exact fun z=>hpos _ (hcI _) z.2
    · exact fun z=>hUp _ (hcI _) z.2
    · intro z
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hL.le).trans (hLo _ (hcI _) z.2)
      refine mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2) (by linarith)
    · exact fun z=>hM _ (hcI _) z.2
    · exact continuous_norm.aestronglyMeasurable
    · intro z v
      refine (hA _ (hcI _) z.2 v).trans ?_
      have hz:‖z.2‖≤‖z‖:=norm_snd_le z
      apply mul_le_mul_of_nonneg_right _ (hpos _ (hcI _) _ _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hD
  obtain ⟨K,hK,h⟩:=hr
  let B:=1+|l|+|u|
  have hB:1≤B:=by dsimp [B];linarith [abs_nonneg l,abs_nonneg u]
  refine ⟨K*B^n,mul_nonneg hK (pow_nonneg (zero_le_one.trans hB) _),?_⟩
  intro s hs x
  have M:‖(s,x)‖≤|l|+|u|+‖x‖:=by
    change max |s| ‖x‖≤_
    have hl':-|l|≤s:=(neg_abs_le l).trans hs.1
    have hu':s≤|u|:=hs.2.trans (le_abs_self u)
    have ha:|s|≤|l|+|u|:=by rw [abs_le];constructor <;> linarith [abs_nonneg l,abs_nonneg u]
    exact max_le (ha.trans (le_add_of_nonneg_right (norm_nonneg x))) (le_add_of_nonneg_left (by positivity))
  have hZ:1+‖(s,x)‖≤B*(1+‖x‖):=by
    dsimp only [B]
    nlinarith only [M,mul_nonneg (add_nonneg (abs_nonneg l) (abs_nonneg u)) (norm_nonneg x)]
  have h' := h (s,x)
  change ‖∫v,A (clip s) x v‖≤K*(1+‖(s,x)‖)^n*(∫v,p (clip s) x v) at h'
  rw [hcs s hs] at h'
  have hP:0≤∫v,p s x v:=integral_nonneg (hpos _ hs _)
  refine h'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hZ n) hK) hP).trans_eq ?_)
  rw [mul_pow];ring

/-- True signed and positive observed mass can be integrated with the same gain
constant for all retained-coordinate derivatives. No derivative in gain is
counted in the logarithmic score; it is only a compact parameter. -/
theorem signedJets (p:ℝ→X×V→ℝ)(F:ℝ→X×V→E){l u C L c b:ℝ}
    (hlu:l≤u)(hC:0<C)(hL:0<L)(hc:0<c)(hb:0<b)
    (hp:∀s∈Icc l u,ContDiff ℝ ∞ (p s))(hF:∀s∈Icc l u,ContDiff ℝ ∞ (F s))
    (hUp:∀s∈Icc l u,∀z,p s z≤C*exp (-c*‖z‖^2))
    (hLo:∀s∈Icc l u,∀z,L*exp (-b*‖z‖^2)≤p s z)
    (e:ℕ→ℕ)(hR:∀n:ℕ,∃D≥0,∀s∈Icc l u,∀z,‖iteratedFDeriv ℝ n (F s) z‖≤D*(1+‖z‖)^(e n)*p s z):
    let mass:=fun s x=>∫v:V,p s (x,v)
    let num:=fun s x=>∫v:V,F s (x,v)
    (∀s∈Icc l u,∀x,0<mass s x) ∧
    (∀s∈Icc l u,ContDiff ℝ ∞ (num s)) ∧
    ∀n:ℕ,∃D≥0,∀s∈Icc l u,∀x,‖iteratedFDeriv ℝ n (num s) x‖≤D*(1+‖x‖)^(e n)*mass s x:=by
  intro mass num
  let I:=ContinuousLinearMap.inl ℝ X V
  let J:=fun (n:ℕ)(s:ℝ)(x:X)(v:V)=>iteratedFDeriv ℝ n (fun y=>F s (y,v)) x
  have hco(n:ℕ)(s:ℝ)(hs:s∈Icc l u)(x:X):Continuous (J n s x):=by
    let P:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=E) (fun _:Fin n=>I)
    have h:Continuous (fun v:V=>P (iteratedFDeriv ℝ n (F s) (x,v))):=
      P.continuous.comp (((hF s hs).continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id))
    exact h.congr (fun v=>(slice_jet (F s) (hF s hs) n x v).symm)
  have hpos(s:ℝ)(hs:s∈Icc l u)(z:X×V):0<p s z:=lt_of_lt_of_le (by positivity) (hLo s hs z)
  have hgCap(t:ℝ)(ht:0<t):Integrable (fun v:V=>exp (-t*‖v‖^2)) volume:=PosteriorEntropyEnvelope.gaussian_volume_integrable ht
  have hvUp {a:ℝ}(ha:0≤a)(x:X)(v:V):exp (-a*‖(x,v)‖^2)≤exp (-a*‖v‖^2):=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,v)) 2) (by linarith))
  have hU(s:ℝ)(hs:s∈Icc l u)(x:X)(v:V):p s (x,v)≤C*exp (-c*‖v‖^2):=
    (hUp _ hs _).trans (mul_le_mul_of_nonneg_left (hvUp hc.le x v) hC.le)
  have hInt(s:ℝ)(hs:s∈Icc l u)(x:X):Integrable (fun v:V=>p s (x,v)) volume:=by
    refine ((hgCap c hc).const_mul C).mono'
      (((hp s hs).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun v=>?_))
    rw [Real.norm_of_nonneg (hpos _ hs _).le];exact hU s hs x v
  let L':=L*(∫v:V,exp (-b*‖v‖^2))
  have hL':0<L':=mul_pos hL (integral_exp_pos (hgCap b hb))
  have hLow(s:ℝ)(hs:s∈Icc l u)(x:X):L'*exp (-b*‖x‖^2)≤∫v:V,p s (x,v):=by
    have hsQ(v:V):‖(x,v)‖^2≤‖x‖^2+‖v‖^2:=by
      change (max ‖x‖ ‖v‖)^2≤_
      rcases le_total ‖x‖ ‖v‖ with h|h
      · rw [max_eq_right h];nlinarith only [sq_nonneg ‖x‖]
      · rw [max_eq_left h];nlinarith only [sq_nonneg ‖v‖]
    have cmp(v:V):(L*exp (-b*‖x‖^2))*exp (-b*‖v‖^2)≤p s (x,v):=by
      refine le_trans ?_ (hLo s hs _)
      rw [mul_assoc,←exp_add]
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (hsQ v) hb.le])
    have h:=integral_mono ((hgCap b hb).const_mul (L*exp (-b*‖x‖^2))) (hInt s hs x) cmp
    rw [integral_const_mul] at h
    convert h using 1
    dsimp [L'];ring
  have hDom(n:ℕ)(s:ℝ)(hs:s∈Icc l u):∃B:V→ℝ,Integrable B volume ∧ ∀x v,‖J n s x v‖≤B v:=by
    obtain ⟨D,hD,hD'⟩:=hR n
    obtain ⟨B,hB,hAbs⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hc (e n)
    refine ⟨fun v=>(D*C*B)*exp (-(c/2)*‖v‖^2),(hgCap _ (by positivity)).const_mul _,?_⟩
    intro x v
    let w:X×V:=(x,v)
    calc
      ‖J n s x v‖ ≤ D*(1+‖w‖)^(e n)*p s w:=(slice_bound (F s) (hF s hs) n x v).trans (hD' s hs w)
      _ ≤ D*(1+‖w‖)^(e n)*(C*exp (-c*‖w‖^2)):=mul_le_mul_of_nonneg_left (hUp s hs w) (by positivity)
      _ = (D*C)*((1+‖w‖)^(e n)*exp (-c*‖w‖^2)):=by ring
      _ ≤ (D*C)*(B*exp (-(c/2)*‖w‖^2)):=mul_le_mul_of_nonneg_left (hAbs _ (norm_nonneg _)) (mul_nonneg hD hC.le)
      _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (hvUp (by linarith) x v) (by positivity)
  have hFib(s:ℝ)(hs:s∈Icc l u):ContDiff ℝ ∞ (num s) ∧
      ∀n x,iteratedFDeriv ℝ n (num s) x=∫v,J n s x v:=by
    have hc(v:V):ContDiff ℝ ∞ (fun x=>F s (x,v)):=(hF s hs).comp (contDiff_id.prodMk contDiff_const)
    exact horizontal volume (fun x v=>F s (x,v)) hc
      (fun n x=>(hco n s hs x).aestronglyMeasurable) (fun n=>hDom n s hs)
  refine ⟨fun s hs x=>lt_of_lt_of_le (by positivity) (hLow s hs x),fun s hs=>(hFib s hs).1,?_⟩
  intro n
  obtain ⟨D,hD,hD'⟩:=hR n
  have hA(s:ℝ)(hs:s∈Icc l u)(x:X)(v:V):‖J n s x v‖≤D*(1+‖x‖+‖v‖)^(e n)*p s (x,v):=by
    have hz:‖(x,v)‖≤‖x‖+‖v‖:=max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact ((slice_bound (F s) (hF s hs) n x v).trans (hD' s hs _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hD) (hpos _ hs _).le)
  obtain ⟨B,hB,hBx⟩:=compactRatio (fun s x v=>p s (x,v)) (J n) hlu hC hL' hc hb.le hD (e n)
    hInt (fun s hs x v=>(hpos s hs (x,v)).le) hU hLow (fun s hs x=>(hco n s hs x).aestronglyMeasurable) hA
  exact ⟨B,hB,fun s hs x=>by rw [(hFib s hs).2];exact hBx s hs x⟩

end
end ColdStartV13.VisitTerminalUniformMarginal
#print axioms ColdStartV13.VisitTerminalUniformMarginal.compactRatio
#print axioms ColdStartV13.VisitTerminalUniformMarginal.signedJets
