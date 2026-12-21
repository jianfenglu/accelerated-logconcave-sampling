import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.VisitTerminalActualMixedAdjoints
namespace ColdStartV13.VisitTerminalActualUpperLaw
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSpareRead
noncomputable section
set_option maxHeartbeats 850000
abbrev Block (d m:ℕ):=(Space d×(Fin m→Space d))×Space d
def pack {d m:ℕ}(x:State d (m+1)):Block d m:=((x.1,fun i=>peek i.castSucc x),peek (Fin.last m) x)
def unpack {d m:ℕ}(z:Block d m):State d (m+1):=(z.1.1,WithLp.toLp 2 (fun q:Fin (m+1)×Fin d=>(Fin.snoc (α:=fun _=>Space d) z.1.2 z.2 q.1) q.2))
def equiv (d m:ℕ):State d (m+1)≃L[ℝ]Block d m:=
  ({toFun:=pack,invFun:=unpack,left_inv:=by
      intro x;refine Prod.ext ?_ ?_
      · rfl
      ext q;rcases q with ⟨i,j⟩
      induction i using Fin.lastCases with
      | last=>simp only [unpack,pack,Fin.snoc_last];rfl
      | cast i=>simp only [unpack,pack,Fin.snoc_castSucc];rfl
    right_inv:=by
      intro x;apply Prod.ext
      · refine Prod.ext ?_ ?_
        · rfl
        funext i;ext j
        change (Fin.snoc (α:=fun _=>Space d) x.1.2 x.2 i.castSucc) j=_
        rw [Fin.snoc_castSucc]
      · ext j;change (Fin.snoc (α:=fun _=>Space d) x.1.2 x.2 (Fin.last m)) j=_;rw [Fin.snoc_last]
    map_add':=by intro x y;apply Prod.ext <;>simp only [pack,Prod.fst_add,Prod.snd_add,map_add];rfl
    map_smul':=by intro r x;apply Prod.ext <;>simp only [pack,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply];rfl}:
    State d (m+1)≃ₗ[ℝ]Block d m).toContinuousLinearEquiv
def step {d m:ℕ}(σ τ:ℝ)(x:State d (m+1))(g:Space d):State d (m+1):=
  x+atom (Fin.last m) ((σ-1) • peek (Fin.last m) x+τ • g)
theorem commutes {d m:ℕ}(C:State d (m+1)≃State d (m+1))
    (hs:∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (ht:∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w)(σ τ:ℝ)(x g):
    C (step σ τ x g)=step σ τ (C x) g:=by unfold step;rw [ht,hs]
theorem reads {d m:ℕ}(σ τ:ℝ)(x:State d (m+1))(g:Space d):
    pack (step σ τ x g)=VisitTerminalNativeUpperScores.read σ τ (pack x,g):=by
  change ((_,fun i:Fin m=>peek i.castSucc (step σ τ x g)),peek (Fin.last m) (step σ τ x g))=
    ((x.1,fun i:Fin m=>peek i.castSucc x),σ • peek (Fin.last m) x+τ • g)
  apply Prod.ext
  · apply Prod.ext
    · change x.1+0=x.1;rw [add_zero]
    · funext i
      change peek i.castSucc (x+atom (Fin.last m) _) = peek i.castSucc x
      rw [map_add (peek i.castSucc),peek_atom,ite_eq_right (Fin.castSucc_ne_last i),add_zero]
  · change peek (Fin.last m) (x+atom (Fin.last m) ((σ-1) • peek (Fin.last m) x+τ • g))=σ • peek (Fin.last m) x+τ • g
    rw [map_add (peek (Fin.last m)),peek_atom,ite_eq_left rfl,sub_smul,one_smul];abel
theorem tagged {d m:ℕ}(η:Fin m→ℝ)(p w:Space d)(U:ArraySpace (m+1) d)(x:Space d)(σ τ:ℝ):
    (x,attenuateSample (lift (spareCompletion η)) (lift (basis (Fin.last m))) σ τ p (U,w))=
      step σ τ (x,replaceProjection (lift (spareCompletion η)) p U) w:=by
  apply Prod.ext
  · change x=x+0;rw [add_zero]
  · ext q;rcases q with ⟨i,j⟩
    rw [attenuation_changes_only_spare]
    induction i using Fin.lastCases with
    | last=>
      rw [ite_eq_left rfl]
      let A:=replaceProjection (lift (spareCompletion η)) p U
      change σ*A (Fin.last m,j)+τ*w j=A (Fin.last m,j)+basis (Fin.last m) (Fin.last m)*((σ-1)*A (Fin.last m,j)+τ*w j)
      rw [show basis (Fin.last m) (Fin.last m)=1 from ite_eq_left rfl,one_mul];ring
    | cast i=>
      rw [ite_eq_right (Fin.castSucc_ne_last i)]
      change _=_+basis (Fin.last m) i.castSucc*_
      rw [show basis (Fin.last m) i.castSucc=0 from ite_eq_right (Fin.castSucc_ne_last i),zero_mul,add_zero]
      rfl
/-- Full tagged physical lift, not an assumed upper law. Both original Gaussian
inputs and the retained finite chart C operate on the same draw; C may shear Y. -/
theorem actual {R:Type*}[MeasurableSpace R]{d m:ℕ}(ρ:Measure (Space d×Space d))[IsProbabilityMeasure ρ]
    (κ:Measure R)[IsProbabilityMeasure κ](B:R→ArraySpace (m+1) d)(mB:Measurable B)(η:Fin m→ℝ)
    (C:State d (m+1)≃State d (m+1))(hC:Continuous C)
    (hs:∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (ht:∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w)(σ τ:ℝ):
    let γ:=stdGaussian (Space d)
    let J:=lift (d:=d) (spareCompletion η)
    let old:=fun z:(Space d×Space d)×R=>(z.1.2,replaceProjection J z.1.1 (B z.2))
    let high:=fun z:(Space d×Space d)×(R×Space d)=>(z.1.2,attenuateSample J (lift (basis (Fin.last m))) σ τ z.1.1 (B z.2.1,z.2.2))
    let μ:=((ρ.prod κ).map old).map C
    let ν:=((ρ.prod (κ.prod γ)).map high).map C
    (((μ.map pack).prod γ).map (VisitTerminalNativeUpperScores.read σ τ))=ν.map pack:=by
  intro γ J old high μ ν
  have mo:Measurable old:=by dsimp [old,replaceProjection];fun_prop
  have mh:Measurable high:=by dsimp [high,attenuateSample,replaceProjection];fun_prop
  have mp:Measurable (pack (d:=d) (m:=m)):=(equiv d m).continuous.measurable
  let P:=pack ∘ C ∘ old
  let Q:=pack ∘ C ∘ high
  have mP:Measurable P:=mp.comp (hC.measurable.comp mo)
  have mQ:Measurable Q:=mp.comp (hC.measurable.comp mh)
  have eP:μ.map pack=(ρ.prod κ).map P:=by rw [show μ=((ρ.prod κ).map old).map C from rfl,Measure.map_map mp hC.measurable,Measure.map_map (mp.comp hC.measurable) mo];rfl
  have eQ:ν.map pack=(ρ.prod (κ.prod γ)).map Q:=by rw [show ν=((ρ.prod (κ.prod γ)).map high).map C from rfl,Measure.map_map mp hC.measurable,Measure.map_map (mp.comp hC.measurable) mh];rfl
  let idG:=id (α:=Space d)
  have mT:= (VisitTerminalNativeUpperScores.read (S:=Space d×(Fin m→Space d)) (E:=Space d) σ τ).continuous.measurable
  have eqP:=Measure.map_prod_map (ρ.prod κ) γ mP (measurable_id:Measurable idG)
  change ((ρ.prod κ).map P).prod (γ.map idG)=_ at eqP
  rw [show γ.map idG=γ from Measure.map_id] at eqP
  have assoc:=measurePreserving_prodAssoc ρ κ γ
  rw [eP,eqP,Measure.map_map mT (mP.prodMap measurable_id),eQ,←assoc.map_eq,Measure.map_map mQ assoc.measurable]
  congr 1;funext z
  change VisitTerminalNativeUpperScores.read σ τ (pack (C (old z.1)),z.2)=pack (C (high (z.1.1,z.1.2,z.2)))
  rw [show high (z.1.1,z.1.2,z.2)=step σ τ (old z.1) z.2 from tagged η z.1.1.1 z.2 (B z.1.2) z.1.1.2 σ τ,
    commutes C hs ht,reads]
end
end ColdStartV13.VisitTerminalActualUpperLaw
#print axioms ColdStartV13.VisitTerminalActualUpperLaw.actual


namespace ColdStartV13.VisitTerminalUpperPhysicalMarks
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitTerminalNativeUpperScores
noncomputable section
set_option maxHeartbeats 780000
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
local notation "Y(" m ")" => E×(Fin m→E)
local notation "X(" m ")" => (E×(Fin m→E))×E
def z {m:ℕ}(P:X(m)→ℝ)(r:ℝ)(q:E)(x:X(m)):=r⁻¹*(fderiv ℝ (Real.log ∘ P) x (0,q)+inner ℝ x.2 q)
def bank {m:ℕ}(P:X(m)→ℝ)(η:Fin m→ℝ)(q:E)(x:X(m)):=
  fderiv ℝ (Real.log ∘ P) x ((0,fun j=>η j • q),0)+∑j,η j*inner ℝ (x.1.2 j) q
def residual {m:ℕ}(P:X(m)→ℝ)(η:Fin m→ℝ)(r:ℝ)(q:E)(x:X(m)):=bank P η q x-(∑j,η j^2)*z P r q x
def pos {m:ℕ}(P:X(m)→ℝ)(J:E→ℝ)(q:E)(x:X(m)):=fderiv ℝ (Real.log ∘ P) x ((q,0),0)+J x.1.1
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contract {m:ℕ}(P:X(m)→ℝ)(η:Fin m→ℝ)(q:E)(c:ℝ)(x:X(m)):
    up P (fun a:Y(m)=>∑j,η j*inner ℝ (a.2 j) q) (0,fun j=>η j • q) (c • q) x=
      bank P η q x+c*(fderiv ℝ (Real.log ∘ P) x (0,q)+inner ℝ x.2 q):=by
  let D:=fderiv ℝ (Real.log ∘ P) x
  let v:Y(m):=(0,fun j=>η j • q)
  have e:(v,c • q)=(v,(0:E))+c • (0,q):=by simp
  change D (v,c • q)+_+_=D (v,0)+_+_
  rw [e,map_add,map_smul,real_inner_smul_right,smul_eq_mul];ring
/-- The transported correction is eᵀEβ itself, not the error on the old
unattenuated direction and not the old mark contracted by a different norm.
The spare contribution exactly removes |η|² zβ on each side. -/
theorem transverse {m:ℕ}(m₀:Measure X(m))[m₀.IsAddHaarMeasure](P Q:X(m)→ℝ)(hP:ContDiff ℝ 2 P)(pP:∀x,0<P x)
    (hQ:ContDiff ℝ 2 Q)(pQ:∀x,0<Q x)[IsProbabilityMeasure (ColdStartV13.RelativeDeBruijn.densityLaw m₀ P)]
    (η:Fin m→ℝ)(ρ σ τ:ℝ)(hρ:ρ≠0)(hσ:σ≠0)(hστ:σ^2+τ^2=1)(q:E)
    (hLaw:((ColdStartV13.RelativeDeBruijn.densityLaw m₀ P).prod (stdGaussian E)).map (read σ τ)=ColdStartV13.RelativeDeBruijn.densityLaw m₀ Q)
    (iF:Integrable (residual P η ρ q) (ColdStartV13.RelativeDeBruijn.densityLaw m₀ P))
    (iG:Integrable (residual Q η (ρ*σ) q) (ColdStartV13.RelativeDeBruijn.densityLaw m₀ Q))
    (iB:Integrable (fun y:X(m)=>(∑j,η j*inner ℝ (y.1.2 j) q)+inner ℝ y.2 (((-(∑j,η j^2))/(ρ*σ)) • q)) (ColdStartV13.RelativeDeBruijn.densityLaw m₀ Q)):
    let μ:=(ColdStartV13.RelativeDeBruijn.densityLaw m₀ P).prod (stdGaussian E)
    μ[(fun a:X(m)×E=>residual P η ρ q a.1)|(inferInstance:MeasurableSpace X(m)).comap (read σ τ)]=ᵐ[μ]
      (fun a=>residual Q η (ρ*σ) q (read σ τ a)):=by
  intro μ
  let B:=fun a:Y(m)=>∑j,η j*inner ℝ (a.2 j) q
  let v:Y(m):=(0,fun j=>η j • q)
  let c:= (-(∑j,η j^2))/(ρ*σ)
  have hM:old P B v (c • q) σ=residual P η ρ q:=by
    funext x
    change up P B v (σ • (c • q)) x=_
    rw [smul_smul,contract];unfold residual z c;field_simp [hρ,hσ];ring
  have hW:up Q B v (c • q)=residual Q η (ρ*σ) q:=by
    funext x
    rw [contract];unfold residual z c;ring
  have mB:Measurable B:=by dsimp [B];fun_prop
  have E:=projected m₀ P Q hP pP hQ pQ σ τ hστ B mB v (c • q) hLaw (hM.symm ▸ iF) (hW.symm ▸ iG) iB
  simpa only [hM,hW] using E
end
end ColdStartV13.VisitTerminalUpperPhysicalMarks
#print axioms ColdStartV13.VisitTerminalUpperPhysicalMarks.transverse

