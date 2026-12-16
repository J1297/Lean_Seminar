/-!
# Warum funktionieren `constructor` und `exact h.left` / `h.right`?

Idee: Ein Beweis von `P ∧ Q` ist nichts anderes als ein *Paar* aus zwei Beweisen.
Wir schauen uns deshalb zuerst ein ganz normales Zahlenpaar an (Teil 1)
und sehen dann, dass `∧` genauso gebaut ist (Teil 2).
Danach gehen wir den Taktikbeweis Zeile für Zeile durch (Teil 3).

Tipp: Den Cursor in VS Code nacheinander auf jede Zeile setzen und den Infoview beobachten.
-/

namespace UndTauschen

/-! ## Teil 1: ein Paar aus zwei Zahlen -/

-- Eine Struktur mit zwei Feldern. Lean erzeugt dazu automatisch:
--   den Konstruktor  Paar.mk : Nat → Nat → Paar          (zwei Zahlen rein, ein Paar raus)
--   zwei Zugriffe    Paar.erstes, Paar.zweites : Paar → Nat
structure Paar where
  erstes : Nat
  zweites : Nat

#print Paar
-- constructor:
--   Paar.mk (erstes zweites : Nat) : Paar

#eval (Paar.mk 3 5).erstes     -- 3: das erste Feld wieder herausholen

-- Vertauschen: neues Paar bauen (Konstruktor), Felder aus dem alten holen (Zugriffe).
def tausche (p : Paar) : Paar :=
  Paar.mk p.zweites p.erstes

#eval tausche (Paar.mk 3 5)    -- { erstes := 5, zweites := 3 }


/-! ## Teil 2: `∧` ist genau so ein Paar, nur aus Beweisen -/

#print And
-- structure And (a b : Prop) : Prop
-- fields:
--   And.left : a
--   And.right : b
-- constructor:
--   And.intro {a b : Prop} (left : a) (right : b) : a ∧ b
--
-- Vergleich:
--   Paar.mk  : Nat → Nat → Paar      zwei Zahlen   → ein Paar
--   And.intro : a → b → a ∧ b        zwei Beweise  → ein Beweis von „a und b“
--   p.erstes  : Nat                   h.left  : a
--   p.zweites : Nat                   h.right : b

section
variable (P Q : Prop) (h : P ∧ Q)

-- h ist ein Beweis von P ∧ Q, also ein Paar (Beweis von P, Beweis von Q).
#check h.left     -- h.left : P      erstes Feld
#check h.right    -- h.right : Q     zweites Feld

-- Vertauschen wie bei tausche: neues Paar bauen, Felder überkreuz einsetzen.
#check And.intro h.right h.left   -- ⟨h.right, h.left⟩ : Q ∧ P
end


/-! ## Teil 3: derselbe Beweis, einmal als Term, einmal mit Taktiken -/

-- Als Term: genau das Programm tausche, nur für Beweise statt für Zahlen.
-- „fun h =>“ heißt: Gib mir einen Beweis h von P ∧ Q, ich baue daraus einen von Q ∧ P.
theorem und_tausch_term (P Q : Prop) : P ∧ Q → Q ∧ P :=
  fun h => And.intro h.right h.left

-- Mit Taktiken: Die Taktiken bauen genau diesen Term, Stück für Stück.
theorem und_tausch_taktik (P Q : Prop) : P ∧ Q → Q ∧ P := by
  -- Infoview:            P Q : Prop
  --                      ⊢ P ∧ Q → Q ∧ P
  -- Bisheriger Term:     ?_                    (noch alles offen)
  intro h
  -- Infoview:            h : P ∧ Q
  --                      ⊢ Q ∧ P
  -- Bisheriger Term:     fun h => ?_
  -- Das Ziel war ein Pfeil, also eine Funktion. intro schreibt „fun h =>“.
  constructor
  -- Infoview:            case left   ⊢ Q
  --                      case right  ⊢ P
  -- Bisheriger Term:     fun h => And.intro ?_ ?_
  -- Das Ziel Q ∧ P ist ein And. Sein einziger Konstruktor ist
  --   And.intro (left : Q) (right : P)
  -- constructor setzt And.intro ein. Die zwei fehlenden Argumente werden zu zwei Zielen,
  -- in genau dieser Reihenfolge und mit genau diesen Namen: erst left (⊢ Q), dann right (⊢ P).
  exact h.right
  -- Erstes Ziel ⊢ Q. Wo steckt ein Beweis von Q? Im zweiten Feld von h, also h.right.
  -- Bisheriger Term:     fun h => And.intro h.right ?_
  exact h.left
  -- Zweites Ziel ⊢ P. Den Beweis von P liefert das erste Feld: h.left.
  -- Bisheriger Term:     fun h => And.intro h.right h.left       → No goals

-- Andersherum geht es nicht. Nach constructor ist das erste Ziel ⊢ Q,
-- h.left ist aber ein Beweis von P. Zum Ausprobieren die Kommentarzeichen entfernen:
--
-- example (P Q : Prop) : P ∧ Q → Q ∧ P := by
--   intro h
--   constructor
--   exact h.left      -- Type mismatch: h.left has type P but is expected to have type Q
--   exact h.right

-- Variante wie Folie 6, Pattern Matching: das Paar h erst auspacken, dann neu einpacken.
theorem und_tausch_cases (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h with
  | intro p q =>
    -- Infoview:          p : P
    --                    q : Q
    --                    ⊢ Q ∧ P
    exact And.intro q p

end UndTauschen
