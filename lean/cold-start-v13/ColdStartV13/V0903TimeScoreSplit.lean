import ColdStartV13.V0903TimeProjectedPairing
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ColdStartV13.V0903TimeScoreSplit
open MeasureTheory InnerProductSpace
open scoped MeasureTheory
noncomputable section
variable {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]
    [MeasurableSpace E][BorelSpace E]
local notation "A" => (E×E)×E
local notation "B" => E×E
local notation "ip" => inner ℝ

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem int_inner {P:Measure Ω} {a b:Ω→E} (ha:MemLp a 2 P) (hb:MemLp b 2 P) :
    Integrable (fun x=>ip (a x) (b x)) P :=
  (L2.integrable_inner (𝕜:=ℝ) (ha.toLp a) (hb.toLp b)).congr
    ((ha.coeFn_toLp.and hb.coeFn_toLp).mono fun x ⟨u,v⟩=>by
      change ip (ha.toLp a x) (hb.toLp b x)=_
      rw [u,v])

omit [BorelSpace E] in
/-- This is the signed entropy clock identity before the projected
remainder is estimated. The two leading scores are the separate true
momentum regressions at their own receivers. In particular the lower
leading term is not obtained by projecting the upper u·w product. -/
theorem actual (P:Measure Ω)[IsProbabilityMeasure P] (T:Ω→A) (D:A→B) (mt:Measurable T) (md:Measurable D)
    (u₀ n₀ w₀:A→E) (uₓ wₓ:B→E) (z gY gN gO:Ω→E) (β c:ℝ)(pos:0<β)
    (uM:StronglyMeasurable u₀)(xM:StronglyMeasurable uₓ)
    (a:MemLp (u₀ ∘ T) 2 P)(b:MemLp (n₀ ∘ T) 2 P)(e:MemLp (w₀ ∘ T) 2 P)
    (h:MemLp (uₓ ∘ D ∘ T) 2 P)(j:MemLp (wₓ ∘ D ∘ T) 2 P)
    (z₂:MemLp z 2 P)(y₂:MemLp gY 2 P)(n₂:MemLp gN 2 P)(o₂:MemLp gO 2 P)
    (up:(w₀ ∘ T)=ᵐ[P] β • P[z|MeasurableSpace.comap T inferInstance])
    (lo:(wₓ ∘ D ∘ T)=ᵐ[P] β • P[z|MeasurableSpace.comap (D ∘ T) inferInstance])
    (H:ℝ→ℝ)(s:ℝ)
    (rate:HasDerivAt H ((∫x,ip (u₀ (T x)) (c • z x+gY x)+ip (n₀ (T x)) (gN x)+ip (w₀ (T x)) (gO x) ∂P)-
      (∫x,ip (uₓ (D (T x))) ((c • z x+gY x)+c • gN x)+ip (wₓ (D (T x))) (gO x) ∂P)) s) :
    HasDerivAt H
      (c*((∫x,ip (u₀ (T x)) (w₀ (T x)) ∂P)/β-(∫x,ip (uₓ (D (T x))) (wₓ (D (T x))) ∂P)/β)+
        ∫x,ip (u₀ (T x)-uₓ (D (T x))) (gY x)+ip (n₀ (T x)-c • uₓ (D (T x))) (gN x)+
        ip (w₀ (T x)-wₓ (D (T x))) (gO x) ∂P) s := by
  let U:=u₀ ∘ T
  let N:=n₀ ∘ T
  let W:=w₀ ∘ T
  let V:=uₓ ∘ D ∘ T
  let X:=wₓ ∘ D ∘ T
  let L (v q:Ω→E):Ω→ℝ:=fun x=>ip (v x) (q x)
  have i {v q:Ω→E}(v':MemLp v 2 P)(q':MemLp q 2 P):Integrable (L v q) P:=int_inner v' q'
  have hU:=V0903TimeProjectedPairing.observed P T mt u₀ w₀ uM z a z₂ β pos up
  have hV:=V0903TimeProjectedPairing.observed P (D ∘ T) (md.comp mt) uₓ wₓ xM z h z₂ β pos lo
  change (∫x,L U z x ∂P)=_ at hU
  change (∫x,L V z x ∂P)=(∫x,ip (uₓ (D (T x))) (wₓ (D (T x))) ∂P)/β at hV
  apply rate.congr_deriv
  rw [←hU,←hV]
  simp only [inner_add_right,real_inner_smul_right,inner_sub_left,real_inner_smul_left]
  change (∫x,(c*L U z x+L U gY x)+L N gN x+L W gO x ∂P)-
    (∫x,((c*L V z x+L V gY x)+c*L V gN x)+L X gO x ∂P)=
    c*((∫x,L U z x ∂P)-(∫x,L V z x ∂P))+
    ∫x,(L U gY x-L V gY x)+(L N gN x-c*L V gN x)+(L W gO x-L X gO x) ∂P
  have plus (a b:Ω→ℝ)(ia:Integrable a P)(ib:Integrable b P):
      (∫x,a x+b x ∂P)=(∫x,a x ∂P)+(∫x,b x ∂P):=integral_add ia ib
  have triple (a b d:Ω→ℝ)(ia:Integrable a P)(ib:Integrable b P)(id:Integrable d P):
      (∫x,a x+b x+d x ∂P)=(∫x,a x ∂P)+(∫x,b x ∂P)+(∫x,d x ∂P):=
    (plus (fun x=>a x+b x) d (ia.add ib) id).trans (congrArg (·+(∫x,d x ∂P)) (plus a b ia ib))
  have minus (a b:Ω→ℝ)(ia:Integrable a P)(ib:Integrable b P):
      (∫x,a x-b x ∂P)=(∫x,a x ∂P)-(∫x,b x ∂P):=integral_sub ia ib
  rw [triple (fun x=>c*L U z x+L U gY x) (L N gN) (L W gO) (((i a z₂).const_mul c).add (i a y₂)) (i b n₂) (i e o₂),
    plus (fun x=>c*L U z x) (L U gY) ((i a z₂).const_mul c) (i a y₂),
    triple (fun x=>c*L V z x+L V gY x) (fun x=>c*L V gN x) (L X gO) (((i h z₂).const_mul c).add (i h y₂))
      ((i h n₂).const_mul c) (i j o₂),
    plus (fun x=>c*L V z x) (L V gY) ((i h z₂).const_mul c) (i h y₂),
    triple (fun x=>L U gY x-L V gY x) (fun x=>L N gN x-c*L V gN x) (fun x=>L W gO x-L X gO x)
      ((i a y₂).sub (i h y₂)) ((i b n₂).sub ((i h n₂).const_mul c)) ((i e o₂).sub (i j o₂)),
    minus (L U gY) (L V gY) (i a y₂) (i h y₂),minus (L N gN) (fun x=>c*L V gN x) (i b n₂) ((i h n₂).const_mul c),
    minus (L W gO) (L X gO) (i e o₂) (i j o₂)]
  simp only [integral_const_mul]
  ring
end
end ColdStartV13.V0903TimeScoreSplit
#assert_standard_axioms ColdStartV13.V0903TimeScoreSplit.actual
