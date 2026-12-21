import ColdStartV13.VisitTerminalBracketEndpointBudget
namespace ColdStartV13.VisitTerminalSplitBracketFTC
open Set Filter Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.VisitTerminalCappedBracket (cut)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

/-- Final original `[|C_{1/p}-C₀|]` assembly from the matched native
signed derivative, direct term, and full-upper-window #89 estimates.
The precision-specific h domain is not enlarged inside an absolute, and
a shifted upper cost is allowed on the full upper window. -/
theorem actual (L:ℕ)(hL:1≤L)(A:ℝ→ℝ)(D Z:ℝ×ℝ→ℝ)(mD:Measurable D)(mZ:Measurable Z)
    (F G:ℝ→ℝ)(mF:Measurable F)(mG:Measurable G)(nF:∀p,0≤F p)(nG:∀p,0≤G p)
    {C S J K:ℝ}(hC:0≤C)(hS:1≤S)(hJ:0≤J)(hK:0≤K):
    let P:=bracketMeasure L
    let ε:=(2:ℝ)^(-4*(L:ℝ))
    let iStar:=ε*S
    let Q:=fun h p:ℝ=>if h<1/p then |D (h,p)-Z (h,p)| else 0
    let R:=fun h p:ℝ=>if h<1/p then |Z (h,p)| else 0
    (∀p∈Ioc (10:ℝ) (endPoint L),A p=∫h in Ioo 0 (1/p),D (h,p)) →
    Integrable F P → Integrable G P →
    (∫p,F p ∂P)≤exp 2*J → (∫p,G p ∂P)≤exp 2*(4*J+2*K) →
    iStar≤J →
    (∀v∈Ioc (endPoint L) (endPoint L+2),F v≤(2:ℝ)^(20*(L:ℝ))*S ∧
      G v+ε≤(2:ℝ)^(20*(L:ℝ))*S) →
    (∀h∈Ioc (0:ℝ) (1/10),Integrable (R h) P ∧ (∫p,R h p ∂P)≤exp 2*J) →
    (∀h∈Ioc (0:ℝ) (1/10),∀j:ℕ,j<100*L→let a:=10+(j:ℝ)
      a≤1/h→∀v∈Icc (a+2) (a+3),h*(v+2)≤3/2→
      IntegrableOn (Q h) (Icc a (a+1)) ∧ (∫p in Icc a (a+1),Q h p)≤C*sqrt (F v)*sqrt (G v+ε)) →
    average L (fun p=>|A p|)≤(exp 2+2*((2*C*exp 3)*(exp 2+1)))*(J+sqrt (J*K)):=by
  intro P ε iStar Q R hA iF iG aF aG loss endCaps dir window
  have hLR:1≤(L:ℝ):=by exact_mod_cast hL
  apply VisitTerminalBracketEndpointBudget.actual hLR hJ hK
    (by positivity : 0≤(2*C*exp 3)*(exp 2+1)) A D mD hA
  intro h hh
  obtain ⟨iR,bR⟩:=dir h hh
  have mAbsQ:Measurable (fun p:ℝ=>|D (h,p)-Z (h,p)|):=
    continuous_abs.measurable.comp ((mD.sub mZ).comp (measurable_const.prodMk measurable_id))
  have mQ:Measurable (Q h):=mAbsQ.piecewise
    (measurableSet_lt measurable_const (measurable_const.div measurable_id)) measurable_const
  have nQ(p:ℝ):0≤Q h p:=by unfold Q;split <;> positivity
  obtain ⟨iQ,bQ⟩:=VisitTerminalCappedBracket.actual (Q h) F G mQ mF mG nQ nF nG L hL hC hS
    hh.1 hh.2 iF iG (fun j hj ha v hv hh' =>window h hh j hj ha v hv hh') endCaps
  have eq:cut h (Q h)=Q h:=by
    funext p
    unfold cut
    split
    · rfl
    · rename_i hp
      have pp:0<p:=(one_div_pos.mpr hh.1).trans (lt_of_not_ge hp)
      have hh':¬h<1/p:=fun h'=>hp ((le_div_iff₀ hh.1).2
        (by linarith [(lt_div_iff₀ pp).1 h']))
      simp only [Q,ite_eq_right hh']
  rw [eq] at iQ bQ
  let W:=fun p:ℝ=>if h<1/p then |D (h,p)| else 0
  have mAbsW:Measurable (fun p:ℝ=>|D (h,p)|):=
    continuous_abs.measurable.comp (mD.comp (measurable_const.prodMk measurable_id))
  have mW:Measurable W:=mAbsW.piecewise
    (measurableSet_lt measurable_const (measurable_const.div measurable_id)) measurable_const
  have hW(p:ℝ):0≤W p ∧ W p≤R h p+Q h p:=by
    by_cases hp:h<1/p
    · have hRW:|D (h,p)|≤|Z (h,p)|+|D (h,p)-Z (h,p)|:=
        (show |D (h,p)|=|Z (h,p)+(D (h,p)-Z (h,p))| by congr 1;ring).le.trans (abs_add_le _ _)
      simpa only [W,R,Q,ite_eq_left hp] using ⟨abs_nonneg (D (h,p)),hRW⟩
    · simpa only [W,R,Q,ite_eq_right hp,add_zero] using
        (show (0:ℝ)≤0 ∧ (0:ℝ)≤0 from ⟨le_rfl,le_rfl⟩)
  have iW:Integrable W P:=(iR.add iQ).mono' mW.aestronglyMeasurable
    (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (hW p).1];exact (hW p).2)
  refine ⟨iW,?_⟩
  have fB:(∫p,F p ∂P)+iStar≤(exp 2+1)*J:=by nlinarith only [aF,loss]
  have gB:(∫p,G p ∂P)+iStar≤(exp 2+1)*(4*J+2*K):=by nlinarith only [aG,loss,hJ,hK]
  have e₀:0≤exp 2+1:=by positivity
  have sN(η:ℝ):sqrt ((exp 2+1)*η)=sqrt (exp 2+1)*sqrt η:=sqrt_mul e₀ η
  have fN:0≤(∫p,F p ∂P)+iStar:=add_nonneg (integral_nonneg nF) (by dsimp [iStar,ε];positivity)
  have bM:(∫p,Q h p ∂P)≤(2*C*exp 3)*(exp 2+1)*sqrt J*sqrt (4*J+2*K):=by
    refine bQ.trans ?_
    calc
      _ ≤ (2*C*exp 3)*sqrt ((exp 2+1)*J)*sqrt ((exp 2+1)*(4*J+2*K)):=by gcongr
      _ = (2*C*exp 3)*(sqrt (exp 2+1))^2*sqrt J*sqrt (4*J+2*K):=by
        rw [sN,sN]
        ring
      _ = _:=by rw [sq_sqrt e₀]
  calc
    _ ≤ ∫p,R h p+Q h p ∂P:=integral_mono iW (iR.add iQ) (fun p=>(hW p).2)
    _ = (∫p,R h p ∂P)+(∫p,Q h p ∂P):=integral_add iR iQ
    _ ≤ _:=add_le_add bR bM
end
end ColdStartV13.VisitTerminalSplitBracketFTC
#print axioms ColdStartV13.VisitTerminalSplitBracketFTC.actual
