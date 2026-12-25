
def btree_size(t):
    if t[0] == "leaf":
        return 1
    return 1 + btree_size(t[1]) + btree_size(t[2])

def btree_mirror(t):
    if t[0] == "leaf":
        return t
    return ("node", btree_mirror(t[2]), btree_mirror(t[1]))

def btree_leaf_sum(t):
    if t[0] == "leaf":
        return t[1]
    return btree_leaf_sum(t[1]) + btree_leaf_sum(t[2])

def btree_leaf_count(t):
    if t[0] == "leaf":
        return 1
    return btree_leaf_count(t[1]) + btree_leaf_count(t[2])

def btree_depth(t):
    if t[0] == "leaf":
        return 1
    return 1 + max(btree_depth(t[1]), btree_depth(t[2]))

def btree_max_leaf(t):
    if t[0] == "leaf":
        return t[1]
    return max(btree_max_leaf(t[1]), btree_max_leaf(t[2]))

def leaf_sum_inc(t) -> int:
    if t[0] == "leaf":
        return t[1] + 1
    return leaf_sum_inc(t[1]) + leaf_sum_inc(t[2])
