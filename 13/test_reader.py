"""Small positive and negative checks of the proof reader."""
import json
import subprocess
import unittest
from check import HERE, NATIVE, cases, continuation, read_tree, unpack, projection


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["make", "-s", "-C", NATIVE], check=True)

    def test_four_selections(self):
        for k, n in ((8, 8), (8, 9), (9, 9), (9, 10)):
            with self.subTest(k=k, n=n):
                projection(k, n, True, "0"*n)

    def test_incomplete(self):
        w = "0"*13
        f = [3, -1] + [0]*12
        events = [["start", w, 1], ["split", "", f], ["leaf", "0", [0]],
                  ["leaf", "1", [0]], ["end", dict(word=w, open=0, new=0, leaves=2, splits=1)]]
        pending, leaves, _ = read_tree(w, events, "", [], [["prefix"]])
        self.assertEqual(pending, [])
        self.assertEqual(leaves[0][0], [[-4, 1]+[0]*12])
        self.assertEqual(leaves[1][0], [f])
        del events[3]
        with self.assertRaises(AssertionError):
            read_tree(w, events, "", [], [["prefix"]])
        todo, _ = cases(events[1:-1], "", [], [["prefix"]])
        self.assertEqual(todo, [("1", [f])])

    def test_shared(self):
        state, groups = json.loads(unpack(HERE/"example/shared.zst"))
        word = state["word"]
        self.assertEqual(word, "0111111011101")
        todo = [(p, rows) for p, rows, *_ in state["todo"]]
        self.assertEqual(len(todo), 29)
        group, = groups
        group.update(count=29, leaves=1)
        batch = dict(method="ancestor89", scope="windows89", groups=groups,
                     added=1, closed=29, open=0)
        left, _, count = continuation(word, todo, state["rules"], batch, True)
        self.assertEqual((left, count), ([], 1))
        # One descendant no longer agrees on the common inequalities.
        todo[-1][1][0][0] += 1
        with self.assertRaises(AssertionError):
            continuation(word, todo, state["rules"], batch, False)
        todo[-1][1][0][0] -= 1
        group["keep"][0] = len(group["prefix"])
        with self.assertRaises(AssertionError):
            continuation(word, todo, state["rules"], batch, False)


if __name__ == "__main__":
    unittest.main()
