import ColdStartV13.V0903TimeWindowLaw
import ColdStartV13.V0903TimeWindowJoint
import ColdStartV13.V0903TimeObservedWeak

namespace ColdStartV13.V0903TimeObservedKL
open Real Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.V0903TimeWindow (window clockScore)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped ENNReal Topology
noncomputable section

private theorem relabel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] (m : Measure S) (n : Measure T)
    (e : S≃ᵐT) (he : MeasurePreserving e m n) (f : S→ℝ) (hf : Measurable f) :
    (densityLaw m f).map e=densityLaw n (f ∘ e.symm) := by
  apply Measure.ext_of_lintegral _
  intro φ hφ
  rw [lintegral_map hφ e.measurable]
  refine (lintegral_withDensity_eq_lintegral_mul m hf.ennreal_ofReal (hφ.comp e.measurable)).trans ?_
  let w:=fun x:T=>ENNReal.ofReal (f (e.symm x))
  have mw:Measurable w:=(hf.comp e.symm.measurable).ennreal_ofReal
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul n mw hφ).symm
  rw [←he.map_eq,lintegral_map (mw.mul hφ) e.measurable]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (f x)*φ (e x)=ENNReal.ofReal (f (e.symm (e x)))*φ (e x)
  rw [e.symm_apply_apply]

variable {S E D : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
    [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    {d : ℕ}
local notation "X" => Space d
local notation "Tape" => (S×X)×X

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] in
/-- The time derivative of entropy of the actual two-clock observation.
The only latent operation is a fixed permutation retaining either (Y,N,O)
or (x,O); old densities and both genuine nondegenerate Windows are allowed
to change, including their normalization. No density law or differentiability
of the retained entropy is assumed. -/
theorem actual (m : Measure S) [SFinite m] (n : Measure E) [n.IsAddHaarMeasure] [SFinite n] (hn : HasGaussianMass n)
    (q : Measure D) [SFinite q] (hq : HasGaussianMass q)
    (hqP : ∀a:ℝ,0<a→0<∫y:D,exp (-a*‖y‖^2) ∂q)
    (dropMap : Tape≃ₗᵢ[ℝ]E×D)
    (hπ : MeasurePreserving dropMap ((m.prod (volume : Measure X)).prod (volume : Measure X)) (n.prod q))
    (f j : ℝ→S→ℝ) (A B : ℝ→S→L[ℝ]X) (u : ℝ→ℝ) (v : ℝ) {s : ℝ}
    (hA : ContDiffAt ℝ 1 A s) (hB : ContDiffAt ℝ 1 B s) (hu : ContDiffAt ℝ 1 u s) (huP : 0<u s) (hv : 0<v)
    {L U H a b : ℝ} (hL : 0<L) (hU : 0<U) (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hOld : ∀ᶠ t in 𝓝 s, Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun r=>f r z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (g : E→ℝ) (hg : TameRatio g 1) :
    let γ := stdGaussian X
    let P := fun t=>((densityLaw m (f t)).prod γ).prod γ
    let T := fun t (w:Tape)=>((w.1.1,A t w.1.1+sqrt (u t) • w.1.2),B t w.1.1+sqrt v • w.2)
    let M := fun t=>(P t).map (Prod.fst ∘ dropMap ∘ T t)
    let F := fun t (w:Tape)=>(f t w.1.1*window (u t) (A t w.1.1) w.1.2)*window v (B t w.1.1) w.2
    let J := fun t (w:Tape)=>deriv (fun r=>F r w) t
    let p := fun t x=>∫y,F t (dropMap.symm (x,y)) ∂q
    let dp := fun t x=>∫y,J t (dropMap.symm (x,y)) ∂q
    (klDiv (M s) (densityLaw n g)≠⊤) ∧ HasDerivAt (fun t=>(klDiv (M t) (densityLaw n g)).toReal)
      (∫x,dp s x*logRatio (p s) g x ∂n) s ∧
      M s=densityLaw n (p s) ∧ Continuous (p s) ∧ Continuous (dp s) ∧ (∀x,0<p s x) ∧
      (∀(φ:E→ℝ),Measurable φ→∀ K:ℝ,0≤K→(∀x,‖φ x‖≤K)→
        HasDerivAt (fun t=>∫x,φ x ∂M t) (∫x,φ x*dp s x ∂n) s) ∧
      ∃l>0,∃u>0,∃a>0,∃b>0,∃H≥0,∀x,l*exp (-b*‖x‖^2)≤p s x ∧
        p s x≤u*exp (-a*‖x‖^2) ∧ ‖dp s x‖≤H*exp (-a*‖x‖^2) := by
  intro γ P T M F J p dp
  obtain ⟨l,hl,c,hc,k,hk,r,hr,t₀,ht₀,H₁⟩ := V0903TimeWindowJoint.append f j A u hA hu huP hL hU hH ha hb hOld
  let B' := fun t=>(B t).comp (fst ℝ S X)
  have hB' : ContDiffAt ℝ 1 B' s := hB.clm_comp contDiffAt_const
  obtain ⟨l',hl',c',hc',k',hk',r',hr',t₁,ht₁,H₂⟩ := V0903TimeWindowJoint.append _ _ B' (fun _=>v) hB'
    contDiffAt_const hv hl hc hk hr ht₀ H₁
  have near : ∀ᶠ t in 𝓝 s,Continuous (F t) ∧ Continuous (J t) ∧ ∀z,HasDerivAt (fun u=>F u z) (J t z) t ∧
      l'*exp (-t₁*‖z‖^2)≤F t z ∧ F t z≤c'*exp (-r'*‖z‖^2) ∧ ‖J t z‖≤k'*exp (-r'*‖z‖^2) := by
    filter_upwards [H₂] with t ht
    obtain ⟨hf,hj,H⟩ := ht
    have e (z:Tape) := (H z).1.deriv
    refine ⟨hf,?_,?_⟩
    · convert hj using 1
      exact funext e
    · intro z
      have E : J t z=_ := (H z).1.deriv
      exact ⟨(H z).1.congr_deriv E.symm,(H z).2.1,(H z).2.2.1,E.symm ▸ (H z).2.2.2⟩
  let e := dropMap.toHomeomorph.toMeasurableEquiv
  obtain ⟨δ,hδ,good⟩ := Metric.mem_nhds_iff.mp (near.and (hOld.and (hu.continuousAt.eventually (lt_mem_nhds huP))))
  let I := Metric.ball s δ
  have laws (t) (ht:t∈I) : M t=(densityLaw (n.prod q) ((F t) ∘ dropMap.symm)).fst := by
    have h := good ht
    have pos (z:S) : 0≤f t z := (mul_pos hL (exp_pos _)).le.trans (h.2.1.2.2 z).2.1
    have O := V0903TimeWindowLaw.both m (f t) h.2.1.1.measurable pos (A t) (B t)
      (A t).continuous.measurable (B t).continuous.measurable h.2.2 hv
    change (P t).map (T t)=densityLaw ((m.prod (volume : Measure X)).prod (volume : Measure X)) (F t) at O
    have mT : Measurable (T t) := by dsimp [T];fun_prop
    change _=(densityLaw (n.prod q) ((F t) ∘ e.symm)).map Prod.fst
    rw [←relabel _ _ e hπ _ h.1.1.measurable,←O,Measure.map_map e.measurable mT,
      Measure.map_map measurable_fst (e.measurable.comp mT)]
    rfl
  have env (t) (ht:t∈I) (z:E×D) :
      l'*exp (-t₁*‖z‖^2)≤F t (dropMap.symm z) ∧ F t (dropMap.symm z)≤c'*exp (-r'*‖z‖^2) ∧
      ‖J t (dropMap.symm z)‖≤k'*exp (-r'*‖z‖^2) := by simpa only [dropMap.symm.norm_map] using ((good ht).1.2.2 (dropMap.symm z)).2
  have hs : s∈I := Metric.mem_ball_self hδ
  obtain ⟨hfin,hDK⟩ := V0903TimeMarginalKL.actual n hn q hq hqP (fun t=>F t ∘ dropMap.symm)
    (fun t=>J t ∘ dropMap.symm) I Metric.isOpen_ball hs hl' hc' hk' hr' ht₁
    (fun t ht=>⟨(good ht).1.1.comp dropMap.symm.continuous,(good ht).1.2.1.comp dropMap.symm.continuous⟩)
    (fun t ht z=>((good ht).1.2.2 (dropMap.symm z)).1) env g hg
  obtain ⟨Lp,hLp,Up,hUp,Hp,hHp,bounds⟩ := V0903TimeMarginal.actual q hq hqP (fun t=>F t ∘ dropMap.symm)
    (fun t=>J t ∘ dropMap.symm) I Metric.isOpen_ball hl' hc' hk' hr' ht₁
    (fun t ht=>⟨(good ht).1.1.comp dropMap.symm.continuous,(good ht).1.2.1.comp dropMap.symm.continuous⟩)
    (fun t ht z=>((good ht).1.2.2 (dropMap.symm z)).1) env
  have law' (t) (ht:t∈I) : M t=densityLaw n (p t) := by
    rw [laws t ht]
    apply V0903TimeObservedWeak.marginal _ _ _ ((good ht).1.1.comp dropMap.symm.continuous).measurable
      (fun z=>(mul_pos hl' (exp_pos _)).le.trans (env t ht z).1)
    intro x
    refine ((hq r' hr').const_mul c').mono' ((((good ht).1.1.comp dropMap.symm.continuous).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable) (ae_of_all _ fun y=>?_)
    change ‖F t (dropMap.symm (x,y))‖≤c'*exp (-r'*‖y‖^2)
    rw [norm_of_nonneg ((mul_pos hl' (exp_pos _)).le.trans (env t ht (x,y)).1)]
    exact (env t ht (x,y)).2.1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) 2) (by linarith))) hc'.le)
  have pos (t) (ht:t∈I) (x:E) : 0<p t x := (mul_pos hLp (exp_pos _)).trans_le ((bounds t ht).2.2 x).2.1
  refine ⟨by rw [laws s hs];exact hfin,hDK.congr_of_eventuallyEq ?_,law' s hs,(bounds s hs).1,
    (bounds s hs).2.1,pos s hs,?_,⟨Lp,hLp,Up,hUp,r'/2,by positivity,t₁,ht₁,Hp,hHp,fun x=>((bounds s hs).2.2 x).2⟩⟩
  · filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
    rw [laws t ht]
  intro φ mφ K hK bd
  apply V0903TimeObservedWeak.tested n hn M p dp (a:=r'/2) (H:=Hp) (U:=Up) (by positivity) _ φ mφ hK bd
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  refine ⟨law' t ht,(bounds t ht).1,(bounds t ht).2.1,fun x=>⟨((bounds t ht).2.2 x).1,(pos t ht x).le,?_,
    ((bounds t ht).2.2 x).2.2.2⟩⟩
  rw [norm_of_nonneg (pos t ht x).le]
  exact ((bounds t ht).2.2 x).2.2.1

end
end ColdStartV13.V0903TimeObservedKL
#assert_standard_axioms ColdStartV13.V0903TimeObservedKL.actual
