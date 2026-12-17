# Mögliche Prof-Fragen mit Antworten: Vortrag 1 „Programmverifikation mit Lean 4“

Grundlage: `Vortrag_Lean_Einfuehrung.pptx` (sichtbare Folien 1–14, Backup-Folien 15–25),
`Thema.md`, `Termin-Notes.txt` und die Lean-Dateien in `LeanSeminar/`.
Alle Code-Beispiele der Folien 7, 8, 9, 10 und 11 wurden mit Lean 4.35.0 nachgeprüft; sie laufen wie angegeben.

Priorität: ★★★ = sehr wahrscheinlich gefragt · ★★ = gut möglich · ★ = Vertiefung, falls der Prof bohrt.
„Backup F22“ heißt: Die ausgeblendete Folie 22 beantwortet die Frage, dorthin kann man springen.

---

## 0. Lücken-Überblick: Was fehlt oder ist zu knapp?

Abgleich der **sichtbaren** Folien 1–14 mit den Lernzielen und Arbeitsaufträgen aus `Thema.md`:

| Lernziel / Auftrag aus `Thema.md` | Stand im Vortrag | Bewertung |
|---|---|---|
| „Curry–Howard-Korrespondenz an Beispielen erklären“ | nur Folie 14 („eine Aussage ist ein Typ“) und Notizen zu Folie 3; die eigentliche Erklärung liegt auf **Backup F22** | **größte Lücke**: ausdrückliches Lernziel, im Vortrag nie erklärt |
| „erläutern, wie Taktiken Beweisterme erzeugen und welche Rolle der Kernel spielt“ | Folie 3 nennt den Kernel; den Weg Taktik → Term → Kernel zeigt nur **Backup F19** | Lücke: Folie 14 behauptet „Taktik baut den Beweisterm“, gezeigt wird es nie |
| Auftrag 3: beide Aussagen **als Term- und als Taktikbeweis**, `fun`/`intro` erklären | Folie 10 zeigt nur den Taktikbeweis von `P ∧ Q → Q ∧ P`; `P → Q → P` und `fun` kommen nicht vor | Lücke (im Projekt vorhanden: `Step3.lean`) |
| Auftrag 5: `rw` **und `simp`** | `simp` kommt auf keiner sichtbaren Folie vor | kleine Lücke (`Step5.lean` hat es) |
| Termin-Notiz: „Theoretischer Hintergrund – wann ist ein Beweis wirklich korrekt?“ | ein Satz auf Folie 3 („akzeptiert nur korrekte Beweise“) | **vom Prof gewünscht, aber dünn**: Was genau ist vertrauenswürdig? Axiome? `sorry`? `#print axioms`? |
| Abgabe: „welche Aussage bewiesen ist und welche Annahmen oder Modellgrenzen bestehen“ | Folie 2 Notiz „Bewiesen wird die Software, nicht der Laden“; Spezifikation vs. Implementierung nur auf **Backup F17/F21** | Lücke: der Kern von *Programm*verifikation (Spezifikation ↔ Implementierung) fehlt im sichtbaren Teil |
| Auftrag 4: „eingesetzte Rechenlemmata erklären“ | `Nat.succ_mul` (F11) und `Nat.succ_add`/`Nat.add_succ` (Demo) erscheinen ohne Herleitung, warum man sie braucht | zu knapp |
| Auftrag 1: Typfehler / offenes Ziel / falscher Satz unterscheiden | Folie 9 | inhaltlich **ungenau** (siehe Frage 22): ein falscher Satz ist für Lean im Allgemeinen nicht von einem unfertigen Beweis zu unterscheiden. Die eigene Demo (Folie 12, Punkt 3) zeigt genau das. |

Weitere Ungenauigkeiten, die ein Experte bemerken könnte:

- **Folie 14** „jeder Ausdruck hat genau einen Typ“: stimmt nur bis auf definitorische Gleichheit, und `119` allein ist mehrdeutig (Frage 13).
- **Folie 8** `mitPfand g - preis g = 25`: Subtraktion auf `Nat` wird bei 0 abgeschnitten (Frage 16).
- **Folie 4** „summe = summe + 25 ist als Gleichung falsch“: Das ist eine Zuweisung, keine Gleichung. Auch imperative Programme kann man verifizieren (Hoare-Logik, Frage 9).
- **README.md**: „ein falsch behaupteter Satz wird vom Kernel zurückgewiesen“ ist falsch. Zum Kernel kommt nie ein Term, er hat also nichts zurückzuweisen (Frage 22).

Empfehlung, falls noch Zeit ist: Folie 10 um den Termbeweis `fun h => ⟨h.right, h.left⟩` ergänzen (ein Satz: „intro wird zu fun, constructor zu ⟨_,_⟩“). Das schließt die Lücken zu Curry–Howard und Taktik → Term mit minimalem Aufwand. Sonst F19/F22 als Backup griffbereit halten.

---

## A. Vertrauen und Kernel: „Wann ist ein Beweis wirklich korrekt?“

### 1. ★★★ Was genau prüft der Kernel, und warum soll ich ihm vertrauen? (F3)

Lean arbeitet zweistufig:
- Der **Elaborator** (mit Taktiken, Typklassen, Notationen, `simp` usw.) übersetzt den Quelltext in einen vollständig expliziten Term. Er ist groß und **nicht** vertrauenswürdig.
- Der **Kernel** prüft nur diesen fertigen Term: Hat er den behaupteten Typ? Dazu gehören Typinferenz und Prüfung auf definitorische Gleichheit (Ausrechnen/Reduzieren).

Vertraut werden muss nur dem kleinen Kernel, nicht den Taktiken. Das ist das **de-Bruijn-Kriterium**: Beweise werden als Objekte erzeugt, die ein kleiner, unabhängiger Prüfer nachprüfen kann. Deshalb ist auch Automatisierung oder KI-generierter Beweis unkritisch. Zusätzlich gibt es unabhängige Nachprüfer: Das exportierte Ergebnis kann z. B. mit `lean4checker`/`leanchecker` (oder unabhängigen Kernel-Implementierungen) erneut geprüft werden.

### 2. ★★★ Was gehört alles zur „Trusted Computing Base“? Reicht der Kernel? (F3, F2)

Nein, vertraut werden muss außerdem:
1. dem **Kernel** (Implementierung) und der **Logik** dahinter (Konsistenz),
2. den verwendeten **Axiomen** (`#print axioms` zeigt sie),
3. der **Spezifikation**: Beweist der Satz überhaupt, was man meint? (Frage 7)
4. bei ausgeführtem Code: dem **Compiler** und der Laufzeit (Lean kompiliert über C; der Compiler ist nicht verifiziert) sowie Hardware/Betriebssystem,
5. dem **Modell**: Lean beweist etwas über die Lean-Funktion, nicht über die Python-Kasse im Laden.

### 3. ★★★ Wie stellst du sicher, dass kein `sorry` oder selbst gemachtes Axiom im Beweis steckt? (F3, Abgabe)

- `sorry` erzeugt eine Warnung „declaration uses 'sorry'“ und hängt intern vom Axiom `sorryAx` ab.
- `#print axioms pfandZurueck_korrekt` → „does not depend on any axioms“ (nachgeprüft). Unsere Beweise sind also ohne Axiome und sogar konstruktiv.
- Standard-Axiome, die auftauchen können: `propext`, `Quot.sound`, `Classical.choice`. Mit `native_decide` kommt `Lean.ofReduceBool` dazu: Dann vertraut man dem Compiler.
- `lake build` muss ohne Warnungen und Fehler durchlaufen; alle Dateien stehen in `lakefile.toml` unter `roots`.

### 4. ★★ Wird `#eval` auch vom Kernel geprüft? (F5, F11, F12)

Nein. `#eval` führt **kompilierten Code** aus (Interpreter/Compiler), nicht den Kernel. Das ist ein Test, kein Beweis. Für Beweise rechnet der Kernel selbst, z. B. bei `rfl` oder `decide` durch Reduktion. Darum unterscheidet die Aufgabenstellung ausdrücklich „Beispielauswertung mit `#eval`“ und „Korrektheitsbeweis“.

### 5. ★★ Was ist der „Calculus of Inductive Constructions“ genau, und ist Lean exakt CIC? (F3)

- **CoC** (Coquand & Huet, 1988): abhängige Typen, Funktionen, Prop, Universen.
- **CIC** (Coquand & Paulin-Mohring, ~1990): plus **induktive Typen** als Grundbaustein; daraus entstehen Nat, List, ∧, ∨, = usw. samt Rekursoren.
- Lean nutzt eine **Variante**: nicht-kumulative Universen `Sort u`, impredikatives `Prop` mit **definitorischer Beweisirrelevanz**, Quotiententypen als eingebaute Konstante, η-Regeln für Funktionen und Strukturen. Coq/Rocq nutzt ebenfalls eine CIC-Variante (mit kumulativen Universen).
- Kurzantwort: „Abhängige Typtheorie mit induktiven Typen. Programme und Beweise sind Terme, die Typprüfung ist die Beweisprüfung.“

### 6. ★ Ist Leans Logik konsistent? Woher weiß man das? (F3)

Nach Gödel kann ein hinreichend starkes System seine eigene Konsistenz nicht beweisen. Es gibt aber **relative** Konsistenzbeweise: Mario Carneiro (*The Type Theory of Lean*, 2019) gibt ein mengentheoretisches Modell an (ZFC plus Unerreichbare). Daraus folgt: Ist diese Mengenlehre konsistent, dann ist es auch Leans Logik. Nebenbefund dort: Definitorische Gleichheit ist in Leans Theorie theoretisch nicht entscheidbar; der Kernel ist korrekt (sound), aber nicht vollständig. In der Praxis spielt das keine Rolle.

---

## B. Programmverifikation: Spezifikation, Modell, Grenzen

### 7. ★★★ Wer garantiert, dass die Spezifikation stimmt? (F2, F11, Backup F17)

Niemand automatisch: Die Spezifikation ist der Teil, dem man **vertrauen** muss. Darum soll sie
- **viel einfacher** sein als die Implementierung (`n * 25` vs. Schleife; `gesamtpreis` vs. `scanne` mit Zwischensumme),
- von Menschen gelesen und geprüft werden,
- mit `#eval` auf Beispielen plausibel gemacht werden,
- eventuell selbst durch Eigenschaften abgesichert werden.

Verifikation verschiebt die Frage von „Ist der Code richtig?“ zu „Ist die Spezifikation richtig?“, und die ist kürzer und leichter zu prüfen.

### 8. ★★★ Bei `pfandZurueck`: Warum nicht einfach `n * 25` implementieren? Was bringt der Beweis dann? (F11)

Berechtigt: Hier ist die Spezifikation sogar die bessere Implementierung. Das Beispiel ist didaktisch, es zeigt das Muster mit minimalem Aufwand. Der echte Nutzen entsteht, wenn die Implementierung **anders** arbeitet als die Spezifikation: effizienter, mit Zustand, schrittweise. Beispiel aus dem Projekt (Backup F21, `Step2.lean`): `kasse` rechnet mit laufender Zwischensumme, `gesamtpreis` ist die einfache Definition; `kasse_korrekt` beweist die Gleichheit für **jeden** Wagen. Größere Beispiele (z. B. Sortieren) kommen in den Vorträgen 2 und 3.

### 9. ★★ Folie 4 sagt, „summe = summe + 25“ sei als Gleichung falsch. Kann man imperative Programme nicht verifizieren? (F4)

Doch. Das ist eine **Zuweisung**, keine Gleichung, und für imperative Programme gibt es die **Hoare-Logik** mit Vor-/Nachbedingungen und **Schleifeninvarianten** (Floyd/Hoare), umgesetzt z. B. in Dafny, Why3, Frama-C, KeY. Der Punkt der Folie: In funktionalen Programmen gilt **referenzielle Transparenz**, jede Definitionszeile ist eine echte Gleichung, mit der man direkt rechnen (umschreiben) kann. Man braucht keine extra Programmlogik. Die Schleifeninvariante kehrt in Lean als **verallgemeinerte Induktionsaussage** wieder (Zwischensumme bei `scanne`, Frage 34).

### 10. ★★ Beweist du damit, dass die Python-Kasse oder die echte Software korrekt ist? (F2, F4)

Nein. Bewiesen ist eine Aussage über die **Lean-Funktion**. Für echten Code in anderen Sprachen braucht man eine formale Semantik dieser Sprache und eine Übersetzung (z. B. Aeneas für Rust nach Lean). Leans Vorteil: Lean ist selbst **ausführbar**. Die bewiesene Funktion kann man direkt als Programm verwenden; dann bleibt „nur“ das Vertrauen in Compiler und Laufzeit (Frage 2).

### 11. ★★ `Nat` ist unbeschränkt. Echte Kassen rechnen mit 64-Bit-Zahlen. Was ist mit Überlauf? (F5, F11)

Das ist eine **Modellgrenze**: Mit `Nat` gibt es keinen Überlauf, der Satz gilt nur im mathematischen Modell. Lean hat auch `UInt64` (Rechnung modulo 2⁶⁴); dann bräuchte der Satz eine Annahme wie „Gesamtsumme < 2⁶⁴“. Genau solche Annahmen fordert die Aufgabenstellung offenzulegen.

### 12. ★★ Folie 2: „für jeden Artikel, **jederzeit**“: Wie würde man „jederzeit“ formalisieren? (F2)

Durch ein **Zustandsmodell**: Zustände (Bestände), Operationen (Einlagern, Verkauf, Umbuchen) als Funktionen `Zustand → Zustand`. Dann zeigt man eine **Invariante**: Sie gilt im Anfangszustand und bleibt unter jeder Operation erhalten. Per Induktion über die Folge der Operationen gilt sie dann in jedem erreichbaren Zustand. Das ist dieselbe Struktur wie Basisfall + Schritt, nur über Abläufe statt über Zahlen.

---

## C. Funktionale Programmierung und Typen

### 13. ★★★ „Jeder Ausdruck hat genau einen Typ“ (F14): Stimmt das? Was ist mit `119`?

Präzisierung: Jeder **ausgearbeitete Term** hat einen Typ, eindeutig **bis auf definitorische Gleichheit** (`double 0 = 0` ist z. B. definitorisch dasselbe wie `0 = 0`). Im Quelltext ist `119` aber mehrdeutig: Zahlliterale laufen über die Typklasse `OfNat`, `(119 : Int)` ist ebenfalls erlaubt. Ohne Angabe wählt Lean standardmäßig `Nat`. Nach der Ausarbeitung sind das zwei verschiedene Terme mit je einem Typ.

### 14. ★★ Lean hat doch `let mut`, `for`-Schleifen und `IO`. Wie passt das zu „keine Seiteneffekte“? (F4)

Lean hat `do`-Notation mit `let mut`, `for`, `while`, `return`. Das ist **syntaktischer Zucker**, der in reine Funktionen übersetzt wird (Monaden, z. B. `StateT`, `ForIn`). Effekte wie Ein-/Ausgabe stecken im Typ `IO α`: Eine Beschreibung einer Aktion ist selbst ein Wert. Die Logik bleibt rein, Seiteneffekte sind im Typ sichtbar.

### 15. ★★★ Warum muss Lean prüfen, dass die Rekursion terminiert? (F6)

Wegen der **Konsistenz der Logik**. Wäre `def f (n : Nat) : Nat := f n + 1` erlaubt, folgte `f n = f n + 1` und daraus `False`; dann wäre jede Aussage beweisbar. Außerdem sind alle Funktionen total, deshalb ist Verifikation in Lean automatisch **totale Korrektheit** (Terminierung inklusive).
- Strukturelle Rekursion (`n` ist Teil von `n + 1`): Lean erkennt es automatisch, intern wird daraus der Rekursor `Nat.rec`.
- Sonst: wohlfundierte Rekursion mit `termination_by` / `decreasing_by`.
- `partial def` schaltet die Prüfung ab; die Funktion ist dann für Beweise undurchsichtig: Man kann sie ausführen, aber nichts über sie beweisen.

### 16. ★★ `mitPfand g - preis g = 25` (F8): Was macht `-` auf `Nat`, z. B. `3 - 5`?

Abgeschnittene Subtraktion: `3 - 5 = 0` (nachgeprüft). Der Satz stimmt hier, weil `mitPfand g ≥ preis g`. Allgemein ist `Nat`-Subtraktion eine Fehlerquelle, `(a - b) + b = a` gilt z. B. nur für `b ≤ a`. Robuster wäre die Formulierung `mitPfand g = preis g + 25` (gilt sogar ohne `cases`, direkt per `rfl`). Ähnlich: `7 / 0 = 0` ist so definiert, damit Division total ist (Backup-Notiz F9).

### 17. ★★ Rechnet Lean wirklich mit `succ (succ (succ zero))`? Ist das nicht furchtbar langsam? (F6)

Nein. Logisch ist `Nat` unär definiert, aber Kernel und Compiler haben **Sonderbehandlung**: Zahlliterale werden als Binärzahlen (GMP) gespeichert, `Nat.add`, `Nat.mul`, `Nat.div`, Vergleiche usw. werden beschleunigt ausgeführt. Das unäre Modell ist für Beweise (Induktion) gedacht, die Ausführung ist effizient.

### 18. ★ Warum ist in den Mustern `n + 1` erlaubt, obwohl der Konstruktor `Nat.succ n` ist? (F4 vs. F6)

Lean erlaubt `n + 1` als Muster für Nat und übersetzt es in `Nat.succ n`; beides ist derselbe Wert. Der Infoview zeigt `succ n` auch wieder als `n + 1` an. Folie 6 verwendet bewusst die Konstruktornamen, um die Schachteln sichtbar zu machen.

---

## D. Logik und Curry–Howard

### 19. ★★★ Was ist die Curry–Howard-Korrespondenz? Erkläre sie an einem Beispiel. (Lernziel; nur F14; Backup F22)

Aussagen sind Typen, Beweise sind Terme (Programme) dieses Typs:

| Programm | Logik |
|---|---|
| Typ `Nat` | Aussage `P : Prop` |
| Wert `119 : Nat` | Beweis `hp : P` |
| Funktion `A → B` | Implikation „aus A folgt B“ |
| Funktionsanwendung `f a` | Modus ponens |
| Paar `A × B` | Konjunktion `A ∧ B` |
| Summe/Variante | Disjunktion `A ∨ B` |
| abhängige Funktion `(n : Nat) → …` | Allquantor `∀ n` |
| leerer Typ | `False` |

Beispiel: `P → Q → P` hat den Beweis `fun hp _ => hp`, als Programm die konstante Funktion. `P ∧ Q → Q ∧ P` hat den Beweis `fun h => ⟨h.right, h.left⟩`, als Programm das Vertauschen eines Paares. Folge: **Beweisprüfung ist Typprüfung.**

### 20. ★★★ Zeig mir den Termbeweis zu Folie 10. Wie entsteht er aus den Taktiken? (F10; Backup F19)

`#print und_komm` liefert (nachgeprüft): `fun P Q h => ⟨h.right, h.left⟩`.
- `intro h` → `fun h => _`
- `constructor` → `And.intro _ _` bzw. `⟨_, _⟩`, mit zwei Lücken = zwei neue Ziele
- `exact h.right` / `exact h.left` → füllen die Lücken.

Jede Taktik füllt ein Loch im entstehenden Term (Metavariable). „No goals“ heißt: Der Term ist vollständig. Erst dann prüft ihn der Kernel. Für `P → Q → P` (Auftrag 3, auf keiner Folie): Taktikbeweis `intro hp; intro _hq; exact hp`, Termbeweis `fun hp _hq => hp` (`Step3.lean`).

### 21. ★★ Warum gibt es `Prop` getrennt von `Type`? (F14, Backup F22)

- **Beweisirrelevanz**: Zwei Beweise derselben Aussage sind definitorisch gleich; es zählt nur, *dass* es einen gibt.
- **Impredikativität**: `∀ (α : Type), …` landet wieder in `Prop`.
- **Löschung**: Beweise werden bei der Kompilierung entfernt und kosten zur Laufzeit nichts.
- Einschränkung: Aus einem Beweis kann man (im Allgemeinen) keine Daten extrahieren (eingeschränkte Elimination).

`theorem` verlangt einen Typ in `Prop`; sein Beweis wird nicht aufgefaltet. `def` ist für Daten und Programme.

### 22. ★★★ Folie 9: Wie unterscheidet Lean einen falschen Satz von einem noch nicht fertigen Beweis?

**Im Allgemeinen gar nicht.** Ein falscher Satz bedeutet nur: Niemand findet je einen Beweis. Lean meldet weiter „unsolved goals“ oder die Taktik scheitert. `decide` kann „is false“ melden, weil `2 + 2 = 5` **entscheidbar** ist (`Decidable`-Instanz, endliche Rechnung). Für Aussagen über alle `n` geht das nicht.

Die eigene Live-Demo zeigt das: Nach dem Einbau des Fehlers in `double` meldet Lean im Schritt nur `unsolved goals ⊢ (n + n).succ = (n + n).succ.succ` (nachgeprüft), also dieselbe Meldung wie beim offenen Ziel. Dass der Satz *falsch* ist, weiß man erst, wenn man die **Negation beweist**, z. B. `¬ ∀ n, double n = n + n` mit dem Gegenbeispiel `n = 1` (in Lean nachgeprüft).

Zum README: Der **Kernel** weist einen falschen Satz nicht zurück. Er bekommt nie einen Term zu sehen, weil der Elaborator/die Taktik vorher scheitert.

### 23. ★★ Ist jede wahre Aussage beweisbar? (F9)

Nein (Gödels Unvollständigkeitssatz): In jedem konsistenten, hinreichend starken System gibt es wahre, aber unbeweisbare Aussagen. „Nicht beweisbar“ ≠ „falsch“. Für unsere Aufgaben irrelevant, aber deshalb hat Folie 9 eigentlich vier Fälle: Typfehler, unfertig, widerlegt (Negation bewiesen), unentschieden.

### 24. ★★ Ist Lean konstruktiv oder klassisch? Gilt `P ∨ ¬P`? (F10)

Der Kern ist **konstruktiv**. `Classical.em : P ∨ ¬P` ist aber verfügbar, abgeleitet aus dem Axiom `Classical.choice` (mit `propext`/`funext`, Satz von Diaconescu). Unter Curry–Howard hat `P ∨ ¬P` keinen „Programm“-Beweis, man braucht das Axiom; `#print axioms` würde es dann anzeigen. Unsere Beweise brauchen gar keine Axiome. `¬P` ist definiert als `P → False`.

### 25. ★ Was macht `constructor` bei `P ∨ Q`? (F10)

`constructor` wendet den **ersten passenden** Konstruktor des Zieltyps an. Bei `∧` gibt es genau einen (`And.intro`), daher eindeutig. Bei `∨` würde es `Or.inl` wählen, also „zeige P“. Das ist meist nicht gewollt, dafür nimmt man `left`/`right` bzw. `Or.inl`/`Or.inr`. Achtung (Hinweis in F6-Notiz): **Taktik** `constructor` ≠ **Konstruktor** eines Typs, auch wenn sie ihn anwendet.

### 26. ★ Was bedeutet `⊢`? (F9, F10)

Der Sequenz-Strich („turnstile“, Frege/Gentzen): `Γ ⊢ φ` heißt „aus den Annahmen Γ ist φ zu zeigen“. Über/vor ⊢ steht der Kontext (Variablen, Hypothesen), dahinter das Ziel.

---

## E. Taktiken, Gleichheit, Automatisierung

### 27. ★★★ Was macht `rfl` genau? Folie 8 sagt „ausrechnen“. (F8, F11)

`rfl` beweist `a = b`, wenn `a` und `b` **definitorisch gleich** sind: Der Kernel reduziert beide Seiten (Definitionen auffalten, Pattern Matching ausführen, β-Reduktion) bis sie syntaktisch übereinstimmen. Der Beweisterm ist `Eq.refl a`.
- Basisfall `double 0 = 0 + 0`: Beide Seiten reduzieren zu `0`, also klappt `rfl`.
- Induktionsschritt: `double (n+1)` reduziert zu `succ (succ (double n))`, aber `double n` mit unbekanntem `n` bleibt stecken. Gleichheit gilt nur **propositional** (mit Beweis), nicht definitorisch, deshalb `rw` mit `ih`.

### 28. ★★★ Unterschied definitorische vs. propositionale Gleichheit? (F8, F11, F12)

Kernaussage (passt zu den beiden Hälften von Folie 8):

> „`rfl` zeigt Gleichheit durch **Ausrechnen**, `rw` zeigt Gleichheit durch **Ersetzen** mit einer bewiesenen Gleichung, z. B. einer Annahme wie `h`.“

- **Definitorisch**: Gleichheit durch Ausrechnen, vom Kernel automatisch geprüft (`rfl`). Beispiel: `n + 0 ≡ n`.
- **Propositional**: Die Aussage `a = b` hat einen Beweis, der evtl. Induktion braucht. Beispiel: `0 + n = n` (Backup F25), `double n = n + n`.

Welche Gleichungen definitorisch gelten, hängt davon ab, **wie** eine Funktion definiert ist: `+` rekursiert über das **rechte** Argument, deshalb ist `n + 0 = n` per `rfl` beweisbar, `0 + n = n` nicht.

### 29. ★★ Was macht `rw [h]` intern, und warum ist das Ziel danach von selbst zu? (F8, F11)

Für `h : a = b` sucht `rw` alle Vorkommen von `a` im Ziel, abstrahiert sie und baut mit `Eq.mpr`/Kongruenz einen Term, der das Ziel durch das neue Ziel mit `b` ersetzt. Danach versucht `rw` automatisch `rfl`. Darum schließt sich `129 + 25 = 154` von selbst. `rw [double]` verwendet die von Lean erzeugten **Definitionsgleichungen** (equation lemmas) von `double`. Achtung: `rw` schreibt nur von links nach rechts (sonst `rw [← h]`).

### 30. ★★ Woher kommen `Nat.succ_mul`, `Nat.succ_add`, `Nat.add_succ`, und warum braucht man sie? (F11, Demo; Auftrag 4)

Aus der Standardbibliothek (Core), nicht aus Mathlib.
- `Nat.add_succ : n + succ m = succ (n + m)` ist **genau die Definition** von `+` (rekursiv über das rechte Argument), also definitorisch wahr.
- `Nat.succ_add : succ n + m = succ (n + m)` betrifft das **linke** Argument. Das ist nicht definitorisch und selbst per Induktion über `m` bewiesen.
- `Nat.succ_mul : succ n * m = n * m + m` analog für `*` (definiert über das rechte Argument).

Man braucht sie, weil nach `rw [ih]` die rechte Seite `(n+1) + (n+1)` nicht von selbst zur linken Seite wird. Gefunden werden sie über `exact?`/`rw?`, die Dokumentation oder Namenskonventionen (`succ_add` = „succ links bei add“).

### 31. ★★ Warum nicht einfach `simp` oder `omega`? (F11, Demo; Auftrag 5)

Geht: Nach `rw [double, ih]` schließt `omega` das Ziel (nachgeprüft), auch `simp`/`omega` für `x + y = y + x`. Bewusst explizit, weil:
1. die Aufgabenstellung sagt: „Ein kleiner, vollständig erklärter Beweis ist einer umfangreichen Sammlung unverstandener Automatisierung vorzuziehen“,
2. man mit `rw` jeden Schritt im Infoview sieht.

`simp` = Umschreiben mit einer Sammlung markierter Lemmata (`@[simp]`) bis zur Normalform. `omega` = Entscheidungsverfahren für lineare Arithmetik über ℕ/ℤ. Beide erzeugen Beweisterme, die der Kernel prüft, also kein Vertrauensproblem (Frage 1). `simp` fehlt auf den Folien, obwohl Auftrag 5 es verlangt (`Step5.lean`).

### 32. ★ Wie funktioniert `decide`? (F9)

Für eine Aussage `p` mit `Decidable p`-Instanz wertet `decide` die Instanz zu `isTrue`/`isFalse` aus. Der Beweisterm lässt den **Kernel** `decide p` zu `true` reduzieren (`of_decide_eq_true rfl`). Kommt `false` heraus, meldet die Taktik „proved that the proposition is false“. Nur für endliche, berechenbare Aussagen; bei großen Rechnungen langsam (dann `native_decide`, das aber dem Compiler vertraut, Frage 3).

---

## F. Induktion

### 33. ★★★ Woher kommt das Induktionsprinzip in Lean? Ist das ein Axiom? (F11, Demo)

Kein Axiom. Jede `inductive`-Definition erzeugt automatisch einen **Rekursor**, bei `Nat`:
`Nat.rec : motive 0 → ((n : Nat) → motive n → motive (n + 1)) → (t : Nat) → motive t`.
- Ist `motive` ein Datentyp, ist das **Rekursion** (so wird `pfandZurueck` intern übersetzt).
- Ist `motive` eine Aussage (`Prop`), ist das **Induktion**.

Die Taktik `induction n` baut genau einen `Nat.rec`-Term. Deshalb haben Rekursion und Induktion dieselbe Form, und ein Induktionsbeweis **ist** (Curry–Howard) ein rekursives Programm, das für jedes `n` einen Beweis liefert. Gültig ist das, weil jede Zahl durch endlich viele `succ` aus `zero` entsteht (F6). Das ist die Stelle, an der sich der rote Faden „Programme ↔ Beweise“ schließt.

### 34. ★★ Was ist, wenn die Induktion „nicht durchgeht“? Beispiel Kasse mit Zwischensumme. (Backup F21)

Die naive Aussage `scanne 0 wagen = gesamtpreis wagen` ist **zu schwach**: Im Schritt wird `scanne (0 + preis a) rest` gebraucht, die IA spricht aber nur über Startwert `0`. Lösung: **verallgemeinern**, `∀ s, scanne s wagen = s + gesamtpreis wagen`, per Induktion über `wagen` mit allgemeinem `s` (`induction wagen generalizing s`). Daraus folgt der Spezialfall `s = 0`. Das ist das funktionale Gegenstück zur **Schleifeninvariante** (Frage 9), typisch für Programmverifikation.

### 35. ★★ Ist die Induktionsannahme nicht zirkulär? Man nimmt doch an, was man zeigen will. (F11)

Nein: Angenommen wird `P(n)` für **ein festes** `n`, gezeigt wird `P(n+1)`. Daraus folgt mit dem Basisfall `P(0) → P(1) → P(2) → …` jede Zahl. In Lean sieht man das daran, dass `ih` nur über `n` spricht, das Ziel aber über `n + 1`.

### 36. ★ Warum Induktion über `n` und nicht über etwas anderes? Bei `0 + n = n`? (F11, Backup F25)

Man induziert typischerweise über das Argument, über das die Funktion rekursiv definiert ist; dann passt der Schritt zur Definitionsgleichung. `double` rekursiert über `n`. `+` rekursiert über das rechte Argument, darum ist `n + 0 = n` trivial, `0 + n = n` braucht Induktion über `n`.

---

## G. Live-Demo und Werkzeug

### 37. ★★ Der Beweis scheitert nach dem Fehler: Heißt das, das Programm ist falsch? (F12)

Nicht zwingend: Ein scheiternder Beweis kann auch ein falscher Beweis sein (Frage 22). Hier ist es tatsächlich falsch: `#eval double 3` liefert `3`, und das verbleibende Ziel `(n+n).succ = (n+n).succ.succ` ist für jedes `n` unerfüllbar. Umgekehrt gilt: Geht der Beweis durch, ist das Programm korrekt **bezüglich dieser Spezifikation** (Frage 7).

### 38. ★ Was zeigt der Infoview genau, und woher weiß er das? (F10, F12)

Lean läuft als Language Server im Hintergrund und elaboriert die Datei fortlaufend. An jeder Cursorposition zeigt der Infoview den Beweiszustand: alle offenen Ziele mit lokalem Kontext (Hypothesen über ⊢) und Ziel (nach ⊢), dazu Ausgaben von `#check`/`#eval` und Fehlermeldungen.

### 39. ★ Warum Lean und nicht Coq/Rocq, Isabelle oder Dafny?

- **Rocq (Coq)**: ebenfalls CIC-basiert, älter, große Verifikationsprojekte (CompCert).
- **Isabelle/HOL**: einfache Typtheorie (Logik höherer Stufe), starke Automatisierung (Sledgehammer).
- **Dafny**: imperativ mit Vor-/Nachbedingungen, automatisch per SMT-Solver (Z3); vertraut dem Solver, kein prüfbarer Beweisterm.
- **Lean 4**: Beweisassistent **und** effiziente Programmiersprache in einem (sogar Lean selbst ist in Lean geschrieben), kleiner Kernel, sehr große Community-Bibliothek Mathlib, in der Lehre und Mathematik verbreitet, gut für KI-gestützte Beweissuche.

Kurz: Für dieses Seminar zählt, dass Programm und Beweis in derselben Sprache stehen.

### 40. ★ Welche Teile hast du selbst erarbeitet, welche mit KI? (F13; Abgabe)

Die Abgabe verlangt diese Angabe (`Thema.md`). Laut Notiz zu F13: Claude für Beispielcode, Glossar und Folienentwurf. Bereit sein, **jeden** Beweisschritt selbst zu erklären („Erklären können müssen Sie alle abgegebenen Beweise“). Das ist der eigentliche Prüfpunkt hinter dieser Frage. Am besten auch in der README festhalten.

---

## H. Einstieg und Abgrenzung

### 41. ★★★ Du startest mit KI-generierten Mathe-Beweisen. Wie unterscheiden sich mathematische Beweise von Programmbeweisen in Lean? (Einstieg, F2, F10, F11)

**Technisch gar nicht.** Beides ist ein `theorem`, beides baut einen Beweisterm, den derselbe Kernel prüft, mit denselben Taktiken. Ein Programmbeweis ist ein mathematischer Beweis, dessen Gegenstand eine in Lean definierte Funktion ist.

**Der Unterschied liegt im Gegenstand und in der Arbeitsweise:**

| | Mathematik | Programmverifikation |
|---|---|---|
| **Gegenstand** | abstrakte Objekte (ℝ, Gruppen, Primzahlen), meist mit Mathlib | ausführbare Funktionen (`def`) auf Daten wie `Nat`, `List`, eigenen Typen |
| **Aussage** | der Satz selbst ist das Ziel | zwei Teile: **Spezifikation** (was?) und **Implementierung** (wie?); der Satz verbindet beide |
| **Ausführbarkeit** | egal; nicht berechenbare Definitionen (`noncomputable`, klassische Logik) sind normal | die Funktion muss terminieren und läuft wirklich (`#eval`, kompiliert) |
| **Schwierigkeit** | wenige, aber tiefe Ideen | viele flache Fälle: Fallunterscheidungen, Definitionen auffalten, Invarianten finden, Aussagen verallgemeinern (Kasse mit Zwischensumme, Frage 34) |
| **Offene Frage danach** | stimmt die Formalisierung der mathematischen Aussage? | stimmt die Spezifikation (Frage 7), und passt das Modell zur echten Software (Frage 10, 11)? |

Im eigenen Vortrag: `P ∧ Q → Q ∧ P` (F10) ist reine Logik, `pfandZurueck n = n * 25` (F11) ist Programmverifikation, weil eine Implementierung gegen eine Spezifikation geprüft wird. Diese Abgrenzung wurde schon einmal eingefordert (Commit „differentiate math. proofs from program verification“).

**Zur Einstiegsformulierung:** „Lean kann *aber auch* zur Programmverifikation genutzt werden“ klingt nach Nebenanwendung. Lean 4 ist aber ausdrücklich auch als Programmiersprache entworfen und wird in der Industrie zur Verifikation eingesetzt (z. B. bei AWS für die Autorisierungssprache Cedar). Besser die KI-Motivation weiterführen statt abgrenzen:

> „Lean kennt man gerade vor allem durch KI-generierte Mathe-Beweise: Die KI schreibt den Beweis, Lean prüft ihn. Dasselbe Prinzip funktioniert für Programme: Wir können beweisen, dass ein Programm für **alle** Eingaben tut, was es soll, und genau darum geht es heute.“

Das passt zur Notiz zu F3 („egal ob Beweis von Hand oder KI, der Kernel prüft“). Wichtig: Lean **erzeugt** die Beweise nicht, es **prüft** sie. Das ist eine häufige Verwechslung.
