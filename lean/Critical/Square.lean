import Tanglegrams.CommonClusters

/-! A four-leaf certificate for one square of the LCA multigraph. -/

namespace Critical

open Tanglegrams

variable {Label Node : Type*} [DecidableEq Label]

private theorem choose_opposite_pair_end (B : BinaryClades Label Node)
    {u : Node} {a b c : Label} (hab : B.Separates u a b) (hc : c ∈ B.clade u) :
    ∃ p, (p = a ∨ p = b) ∧ B.Separates u p c := by
  rcases Finset.mem_union.mp hc with hc | hc <;> rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨b, Or.inr rfl, Or.inr ⟨hb,hc⟩⟩
  · exact ⟨a, Or.inl rfl, Or.inr ⟨ha,hc⟩⟩
  · exact ⟨a, Or.inl rfl, Or.inl ⟨ha,hc⟩⟩
  · exact ⟨b, Or.inr rfl, Or.inl ⟨hb,hc⟩⟩

private theorem choose_other_child (B : BinaryClades Label Node)
    {u v x : Node} (hu : B.clade u ⊆ B.left x ∨ B.clade u ⊆ B.right x)
    (hleft : ∃ d ∈ B.clade v, d ∈ B.left x)
    (hright : ∃ d ∈ B.clade v, d ∈ B.right x) :
    ∃ d ∈ B.clade v, ∀ z ∈ B.clade u, B.Separates x z d := by
  rcases hu with hu | hu
  · obtain ⟨d,hd,hdright⟩ := hright
    exact ⟨d, hd, fun _ hz => Or.inl ⟨hu hz, hdright⟩⟩
  · obtain ⟨d,hd,hdleft⟩ := hleft
    exact ⟨d, hd, fun _ hz => Or.inr ⟨hu hz, hdleft⟩⟩

/-- The lower comparison ab at uv extends to a square with the
   comparisons pc, qd, and cd, all on a,b,c,d.

   Here x is above u in its tree and y is above v in its tree.
   The two inclusion hypotheses say which parent children contain the
   corresponding lower clades. The meeting hypotheses provide the
   opposite leaves c and d. -/
theorem lift_square (B : BinaryClades Label Node) {u v x y : Node} {a b : Label}
    (huv : B.Separates u a b) (hvu : B.Separates v a b)
    (hux : B.clade u ⊆ B.left x ∨ B.clade u ⊆ B.right x)
    (hvy : B.clade v ⊆ B.left y ∨ B.clade v ⊆ B.right y)
    (huyL : ∃ c ∈ B.clade u, c ∈ B.left y)
    (huyR : ∃ c ∈ B.clade u, c ∈ B.right y)
    (hvxL : ∃ d ∈ B.clade v, d ∈ B.left x)
    (hvxR : ∃ d ∈ B.clade v, d ∈ B.right x) :
    ∃ c ∈ B.clade u, ∃ d ∈ B.clade v,
      ∃ p, (p = a ∨ p = b) ∧ ∃ q, (q = a ∨ q = b) ∧
        B.Separates u p c ∧ B.Separates y p c ∧
        B.Separates x q d ∧ B.Separates v q d ∧
        B.Separates x c d ∧ B.Separates y c d := by
  obtain ⟨c,hc,hcSep⟩ := choose_other_child B hvy huyL huyR
  obtain ⟨d,hd,hdSep⟩ := choose_other_child B hux hvxL hvxR
  obtain ⟨p,hp,hpc⟩ := choose_opposite_pair_end B huv hc
  obtain ⟨q,hq,hqd⟩ := choose_opposite_pair_end B hvu hd
  have hpv : p ∈ B.clade v := by
    rcases hp with rfl | rfl
    · exact hvu.mem_clades.1
    · exact hvu.mem_clades.2
  have hqu : q ∈ B.clade u := by
    rcases hq with rfl | rfl
    · exact huv.mem_clades.1
    · exact huv.mem_clades.2
  exact ⟨c, hc, d, hd, p, hp, q, hq, hpc, hcSep p hpv,
    hdSep q hqu, hqd, hdSep c hc, (hcSep d hd).symm⟩

end Critical

