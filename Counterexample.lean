import Certificates

namespace Leaky

/-- Discharge both lower bounds in one traversal. A small seed must be
    listed as a success or miss an obstruction with the appropriate leak. -/
def test (s k : Nat) : Bool :=
  (decide (3 < k) || (forts.any fun f => f &&& white s == f) ||
     (triples.any fun a => s == a.val)) &&
  (decide (4 < k) || (s == D.val) ||
     (leaky.any fun p => p.1 &&& white s == p.1))

set_option maxHeartbeats 2000000 in
theorem coverage : sweep 11 test = true := by decide +kernel

theorem necessary (s : Seed) :
    (3 < size s.val ∨ s ∈ triples ∨ ∃ f ∈ forts, f &&& white s.val = f) ∧
    (4 < size s.val ∨ s = D ∨ ∃ p ∈ leaky, p.1 &&& white s.val = p.1) := by
  have h := sweep_ok coverage s.val s.isLt
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq, or_assoc] at h
  constructor
  · rcases h.1 with ht | hf | ⟨a,ha,e⟩
    · exact .inl ht
    · exact .inr (.inr hf)
    · exact .inr (.inl ((Fin.ext e : s = a).symm ▸ ha))
  · rcases h.2 with ht | e | hf
    · exact .inl ht
    · exact .inr (.inl (Fin.ext e))
    · exact .inr (.inr hf)

theorem zero_bound {s : Seed} (h : Zero s) : 3 < size s.val ∨ s ∈ triples := by
  rcases (necessary s).1 with ht | ht | ⟨f,hf,e⟩
  · exact .inl ht
  · exact .inr ht
  · have b := of_decide_eq_true (List.all_eq_true.mp validForts f hf)
    exact (trapped b h e).elim

theorem one_bound {s : Seed} (h : One s) : 4 < size s.val ∨ s = D := by
  rcases (necessary s).2 with ht | ht | ⟨p,hp,e⟩
  · exact .inl ht
  · exact .inr ht
  · have b := of_decide_eq_true (List.all_eq_true.mp validLeaky p hp)
    exact (trapped b (h p.2) e).elim

theorem listed {s : Seed} (hs : s ∈ triples) :
    Zero s ∧ size s.val = 3 ∧ ¬Sub s D := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have b := List.all_eq_true.mp validExamples p hp
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at b
  exact ⟨replay_ok b.1.1, b.1.2, b.2⟩

theorem one_witness : One D ∧ size D.val = 4 :=
  ⟨fun i => replay_ok (validPlans i), by decide +kernel⟩

theorem minimum_zero (s : Seed) : Minimum Zero s ↔ s ∈ triples := by
  constructor
  · intro h
    rcases zero_bound h.1 with big | mem
    · have a := listed census.2.2
      have le := h.2 11 a.1
      rw [a.2.1] at le
      exact (Nat.not_le_of_gt big le).elim
    · exact mem
  · intro hs
    have a := listed hs
    refine ⟨a.1, fun t ht => ?_⟩
    rw [a.2.1]
    rcases zero_bound ht with big | mem
    · exact Nat.le_of_lt big
    · exact Nat.le_of_eq (listed mem).2.1.symm

theorem minimum_one (s : Seed) : Minimum One s ↔ s = D := by
  constructor
  · intro h
    rcases one_bound h.1 with big | e
    · have le := h.2 D one_witness.1
      rw [one_witness.2] at le
      exact (Nat.not_le_of_gt big le).elim
    · exact e
  · intro e
    subst s
    refine ⟨one_witness.1, fun t ht => ?_⟩
    rcases one_bound ht with big | rfl
    · rw [one_witness.2]
      exact Nat.le_of_lt big
    · exact Nat.le_refl _

theorem counterexample :
    (∃ s, Minimum Zero s ∧ size s.val = 3) ∧
    (Minimum One D ∧ size D.val = 4) ∧
    ¬ (∃ b, Minimum One b ∧ ∃ a, Minimum Zero a ∧ Sub a b) := by
  refine ⟨⟨11, (minimum_zero 11).mpr census.2.2, (listed census.2.2).2.1⟩,
          ⟨(minimum_one D).mpr rfl, one_witness.2⟩, ?_⟩
  rintro ⟨b,hb,a,ha,sub⟩
  rw [(minimum_one b).mp hb] at sub
  exact (listed ((minimum_zero a).mp ha)).2.2 sub

#print axioms simple
#print axioms census
#print axioms minimum_zero
#print axioms minimum_one
#print axioms counterexample
end Leaky
