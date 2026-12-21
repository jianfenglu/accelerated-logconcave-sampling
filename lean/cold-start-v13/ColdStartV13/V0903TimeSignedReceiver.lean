import ColdStartV13.V0903TimeCurrentBudget

namespace ColdStartV13.V0903TimeSignedReceiver
open MeasureTheory Real Set
open V0903TimeScoreCoordinates (Domain mark continuous_mark)
open RelativeDeBruijn (densityLaw logRatio)
open VisitArrayConditioning (Space)
open OuterTableColumns (bracketMeasure)
open VisitTerminalProjectedLaw (cost)
open scoped ENNReal
noncomputable section
variable {Z U V:Type*}[MeasurableSpace Z][NormedAddCommGroup U][NormedSpace ℝ U][FiniteDimensional ℝ U][MeasurableSpace U][BorelSpace U]
    [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V] {d:ℕ}
local notation "X" => Space d
local notation "ip" => inner ℝ
local notation "Pos" => Ici (10:ℝ)

/-- Precision-integrated error in the actual signed time derivative.
No joint measurability or finiteness of the clock row conditional-expectation
versions is assumed: the two physical density families canonically
supply *all* the necessary measurability. -/
theorem actual (P:Measure Z)[IsProbabilityMeasure P](T:ℝ→Z→U)(mt:∀p,Measurable (T p))(A:U→L[ℝ]V)
    (ν:Measure U)[SFinite ν](τ:Measure V)(F:ℝ→U→ℝ)(F':ℝ→V→ℝ)(g:U→ℝ)(q:V→ℝ)(mg:Measurable g)(mq:Measurable q)
    (mF:Measurable fun w:Pos×U=>F w.1.val w.2)(mF':Measurable fun w:Pos×V=>F' w.1.val w.2)
    (G H K:ℝ→Z→X)(Y N O:X→L[ℝ]U)(Y' O':X→L[ℝ]V)(c L:ℝ)(err:ℝ→ℝ)(X₀ Y₀ Z₀:ℝ≥0∞):
    let u:=fun p=>mark (logRatio (F p) g) Y
    let n:=fun p=>mark (logRatio (F p) g) N
    let w:=fun p=>mark (logRatio (F p) g) O
    let x:=fun p=>mark (logRatio (F' p) q) Y'
    let v:=fun p=>mark (logRatio (F' p) q) O'
    let pos:=fun p=>∫⁻y,ENNReal.ofReal (‖u p y-x p (A y)‖^2+‖n p y-c • x p (A y)‖^2) ∂P.map (T p)
    let norm:=fun p=>ENNReal.ofReal (∫z,‖w p (T p z)-v p (A (T p z))‖^2 ∂P)
    let rows:=fun p=>ENNReal.ofReal (cost P (T p) (G p)+cost P (T p) (H p)+cost P (T p) (K p))
    (∀p,10≤p→(P.map (T p)=densityLaw ν (F p) ∧ Domain («X»:=X) ν (F p) g) ∧
      (P.map (A ∘ T p)=densityLaw τ (F' p) ∧ Domain («X»:=X) τ (F' p) q)) →
    (∀p,10≤p→MemLp (G p) 2 P ∧ MemLp (H p) 2 P ∧ MemLp (K p) 2 P) →
    (∀p,10≤p→err p=
      ∫z,ip (u p (T p z)-x p (A (T p z))) (P[G p|MeasurableSpace.comap (T p) inferInstance] z)+
        ip (n p (T p z)-c • x p (A (T p z))) (P[H p|MeasurableSpace.comap (T p) inferInstance] z)+
        ip (w p (T p z)-v p (A (T p z))) (P[K p|MeasurableSpace.comap (T p) inferInstance] z) ∂P) →
    (∫⁻p,pos p ∂bracketMeasure L)≤X₀ → (∫⁻p,norm p ∂bracketMeasure L)≤Y₀ → (∫⁻p,rows p ∂bracketMeasure L)≤Z₀ →
    (∫⁻p,ENNReal.ofReal |err p| ∂bracketMeasure L)≤ENNReal.ofReal (1/2)*(X₀+Y₀+Z₀) := by
  intro u n w x v pos norm rows dom g₂ rate posB normB rowB
  let Q:=fun p=>densityLaw ν (F p)
  let diff:=fun (S:X→L[ℝ]U)(R:X→L[ℝ]V)(t p:ℝ)(y:U)=>mark (logRatio (F p) g) S y-t • mark (logRatio (F' p) q) R (A y)
  let sq:=fun S R c (p:ℝ)=>∫y,‖diff S R c p y‖^2 ∂Q p
  have ms(S:X→L[ℝ]U)(R:X→L[ℝ]V)(f:ℝ):Measurable (fun p:Pos=>sq S R f p.val):=
    V0903TimeBorelDifferences.actual ν (fun p:Pos=>F p.val) (fun p:Pos=>F' p.val) mF mF'
      (fun p=>(dom p p.property).1.2.1) g q mg mq
      (fun p=>(dom p p.property).1.2.2.2.1.differentiable (by norm_num))
      (fun p=>(dom p p.property).2.2.2.2.1.differentiable (by norm_num)) A S R f
  have iSq(S:X→L[ℝ]U)(R:X→L[ℝ]V)(c p:ℝ)(hp:10≤p):Integrable (fun y=>‖diff S R c p y‖^2) (Q p):=by
    obtain ⟨⟨l₀,d₀⟩,l₁,d₁⟩:=dom p hp
    let :IsFiniteMeasure (densityLaw ν (F p)):=l₀ ▸ (inferInstanceAs (IsFiniteMeasure (P.map (T p))))
    let :IsFiniteMeasure (Q p):=inferInstanceAs (IsFiniteMeasure (densityLaw ν (F p)))
    have a: (Q p).map A=densityLaw τ (F' p):=by dsimp only [Q];rw [←l₀,Measure.map_map A.continuous.measurable (mt p),l₁]
    have rv:MemLp (mark (logRatio (F' p) q) R ∘ A) 2 (Q p):=
      (a.symm ▸ d₁.2.2.2.1 R).comp_of_map A.continuous.measurable.aemeasurable
    exact ((d₀.2.2.2.1 S).sub (rv.const_smul c)).integrable_norm_pow' (p:=2)
  have mp:Measurable (fun p:Pos=>pos p.val):=by
    have eq(p:Pos):pos p.val=ENNReal.ofReal (sq Y Y' 1 p.val+sq N Y' c p.val):=by
      have h:=iSq Y Y' 1 p p.property
      have j:=iSq N Y' c p p.property
      dsimp only [pos,sq]
      rw [(dom p p.property).1.1,←integral_add h j]
      have he:=ofReal_integral_eq_lintegral_ofReal
        (show Integrable (fun y=>‖diff Y Y' 1 p y‖^2+‖diff N Y' c p y‖^2) (Q p) from h.add j)
        (ae_of_all _ (fun y=>add_nonneg (sq_nonneg _) (sq_nonneg _)))
      simpa only [diff,one_smul,u,n,x,Pi.add_apply,Q] using he.symm
    rw [funext eq];exact ((ms Y Y' 1).add (ms N Y' c)).ennreal_ofReal
  have mn:Measurable (fun p:Pos=>norm p.val):=by
    have eq(p:Pos):norm p.val=ENNReal.ofReal (sq O O' 1 p.val):=by
      dsimp only [norm,sq]
      rw [show Q p=P.map (T p) from (dom p p.property).1.1.symm,
        integral_map (mt p).aemeasurable ((dom p p.property).1.1.symm ▸ (iSq O O' 1 p p.property).aestronglyMeasurable)]
      simp only [diff,one_smul,w,v]
    rw [funext eq];exact (ms O O' 1).ennreal_ofReal
  apply V0903TimeCurrentBudget.bracket err pos norm rows mp mn _ X₀ Y₀ Z₀ posB normB rowB
  intro p hp
  obtain ⟨⟨l₀,d₀⟩,l₁,d₁⟩:=dom p hp
  obtain ⟨g₀,g₁,gₓ⟩:=g₂ p hp
  rw [rate p hp]
  exact V0903TimeCurrentBudget.one P (T p) (mt p) A ν τ (F p) g (F' p) q l₀ d₀ l₁ d₁ Y N O Y' O' c (G p) (H p) (K p) g₀ g₁ gₓ
end
end ColdStartV13.V0903TimeSignedReceiver
#assert_standard_axioms ColdStartV13.V0903TimeSignedReceiver.actual
