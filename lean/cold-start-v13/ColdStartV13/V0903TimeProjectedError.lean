import ColdStartV13.KineticCurrentProjection
import ColdStartV13.StandardAxiomAudit
namespace ColdStartV13.V0903TimeProjectedError
open MeasureTheory InnerProductSpace OUProjection
open scoped MeasureTheory
noncomputable section
variable {Ω E:Type*}[m:MeasurableSpace Ω][NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]
local notation "ip" => inner ℝ

/-- The three signed corrections may be priced at their retained
conditional norms because all three tests live on the original
retained receiver, including the pulled-back shear score. -/
theorem tested (P:Measure Ω)[IsProbabilityMeasure P]{n:MeasurableSpace Ω}(hn:n≤m)
    (q z:Ω→E)(qM:StronglyMeasurable[n] q)(q₂:MemLp q 2 P)(z₂:MemLp z 2 P):
    (∫x,ip (q x) (z x) ∂P)=∫x,ip (q x) (P[z|n] x) ∂P := by
  let U:=q₂.toLp q
  let Z:=z₂.toLp z
  let Z':Lp E 2 P:=condExpL2 E ℝ hn Z
  have eq:inner ℝ Z' U=inner ℝ Z U:=
    inner_condExpL2_eq_inner_fun hn Z U (qM.aestronglyMeasurable.congr q₂.coeFn_toLp.symm)
  have C:Z'=ᵐ[P] P[z|n]:=z₂.condExpL2_ae_eq_condExp hn
  have A:(∫x,ip (q x) (z x) ∂P)=inner ℝ Z U:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [q₂.coeFn_toLp,z₂.coeFn_toLp] with x hq hz
    rw [hq,hz,real_inner_comm]
  have B:(∫x,ip (q x) (P[z|n] x) ∂P)=inner ℝ Z' U:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [q₂.coeFn_toLp,C] with x hq hz
    rw [hq,hz,real_inner_comm]
  exact A.trans (eq.symm.trans B.symm)

omit [CompleteSpace E] in
private theorem int {P:Measure Ω}{v w:Ω→E}(a:MemLp v 2 P)(b:MemLp w 2 P):Integrable (fun x=>ip (v x) (w x)) P:=
  (L2.integrable_inner (𝕜:=ℝ) (a.toLp v) (b.toLp w)).congr
    ((a.coeFn_toLp.and b.coeFn_toLp).mono fun x ⟨u,v⟩=>by
      change ip (a.toLp _ x) (b.toLp _ x)=_
      rw [u,v])

theorem three (P:Measure Ω)[IsProbabilityMeasure P]{n:MeasurableSpace Ω}(hn:n≤m)
    (u v w a b c:Ω→E)(mu:StronglyMeasurable[n] u)(mv:StronglyMeasurable[n] v)(mw:StronglyMeasurable[n] w)
    (u₂:MemLp u 2 P)(v₂:MemLp v 2 P)(w₂:MemLp w 2 P)
    (a₂:MemLp a 2 P)(b₂:MemLp b 2 P)(c₂:MemLp c 2 P):
    (∫x,ip (u x) (a x)+ip (v x) (b x)+ip (w x) (c x) ∂P)=
      ∫x,ip (u x) (P[a|n] x)+ip (v x) (P[b|n] x)+ip (w x) (P[c|n] x) ∂P := by
  let : MeasurableSpace Ω:=m
  have a' := memLp_condExp hn a₂
  have b' := memLp_condExp hn b₂
  have c' := memLp_condExp hn c₂
  have triple (a b c:Ω→ℝ)(ia:Integrable a P)(ib:Integrable b P)(ic:Integrable c P):
      (∫x,a x+b x+c x ∂P)=(∫x,a x ∂P)+(∫x,b x ∂P)+(∫x,c x ∂P):=
    (integral_add (ia.add ib) ic).trans (congrArg (·+(∫x,c x ∂P)) (integral_add ia ib))
  rw [triple (fun x=>ip (u x) (a x)) (fun x=>ip (v x) (b x)) (fun x=>ip (w x) (c x))
    (int u₂ a₂) (int v₂ b₂) (int w₂ c₂),
    triple (fun x=>ip (u x) (P[a|n] x)) (fun x=>ip (v x) (P[b|n] x)) (fun x=>ip (w x) (P[c|n] x))
      (int u₂ a') (int v₂ b') (int w₂ c'),
    tested P hn u a mu u₂ a₂,tested P hn v b mv v₂ b₂,tested P hn w c mw w₂ c₂]
end
end ColdStartV13.V0903TimeProjectedError
#assert_standard_axioms ColdStartV13.V0903TimeProjectedError.three
